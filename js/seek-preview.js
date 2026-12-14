/**
 * seek-preview.js — LibreTV 桌面端进度条悬停画面预览
 * 悬停/拖动进度条时，用隐藏的副播放器 seek 到对应时间截帧显示。
 * 仅在支持悬停的指针设备（桌面端）启用。
 */
(function () {
    'use strict';

    var CANVAS_W = 160;
    var CANVAS_H = 90;
    var HOVER_HYSTERESIS_PX = 8; // 拖动防抖：移动超过该距离才刷新
    var MIN_REQUEST_GAP_MS = 250;
    var IDEAL_BUFFER_SEC = 6;

    function isDesktopPointer() {
        // 不做硬性设备门槛：进度条的 mousemove 只会来自鼠标/指针，
        // 纯触屏点按拖动也能获得预览（同 YouTube 行为）
        return true;
    }

    function createSeekPreview(art) {
        if (!isDesktopPointer() || !window.Hls) return null;

        var state = {
            hls: null,
            video: null,
            canvas: null,
            ctx: null,
            box: null,
            timeLabel: null,
            url: null,
            pendingTime: -1,
            appliedTime: -1,
            lastRequestAt: 0,
            lastX: -1e9,
            visible: false,
            destroyed: false,
            frameOk: false,
        };

        // ---- 隐藏副播放器 ----
        var video = document.createElement('video');
        video.muted = true;
        video.preload = 'auto';
        video.crossOrigin = 'anonymous';
        video.playsInline = true;
        video.style.cssText = 'position:absolute;width:2px;height:2px;opacity:0;pointer-events:none;left:-9999px;top:-9999px;';
        document.body.appendChild(video);
        state.video = video;

        var hls = new Hls({
            autoStartLoad: false,
            maxBufferLength: IDEAL_BUFFER_SEC,
            maxMaxBufferLength: IDEAL_BUFFER_SEC,
            maxBufferSize: 8 * 1000 * 1000,
            backBufferLength: 0,
            enableWorker: false,
            lowLatencyMode: false,
        });
        state.hls = hls;

        // ---- 预览浮层 ----
        var box = document.createElement('div');
        box.className = 'libretv-seek-preview';
        box.innerHTML =
            '<canvas class="libretv-seek-preview-canvas" width="' + CANVAS_W + '" height="' + CANVAS_H + '"></canvas>' +
            '<div class="libretv-seek-preview-time"></div>';
        var css = document.createElement('style');
        css.textContent =
            '.libretv-seek-preview{position:absolute;z-index:120;pointer-events:none;display:none;' +
            'background:#000d;border-radius:6px;padding:4px 4px 2px;box-shadow:0 4px 16px #000a;transform:translateX(-50%);}' +
            '.libretv-seek-preview canvas{display:block;border-radius:4px;background:#111;}' +
            '.libretv-seek-preview-time{text-align:center;color:#fff;font-size:12px;line-height:18px;font-family:inherit;}' +
            '.libretv-seek-preview.loading canvas{background:repeating-linear-gradient(45deg,#111,#111 6px,#1a1a1a 6px,#1a1a1a 12px);}';
        document.head.appendChild(css);
        document.body.appendChild(box);
        state.box = box;
        state.canvas = box.querySelector('canvas');
        state.ctx = state.canvas.getContext('2d');
        state.timeLabel = box.querySelector('.libretv-seek-preview-time');

        function formatTime(t) {
            if (!Number.isFinite(t) || t < 0) return '--:--';
            var m = Math.floor(t / 60);
            var s = Math.floor(t % 60);
            var h = Math.floor(m / 60);
            m = m % 60;
            var mm = (m < 10 ? '0' : '') + m;
            var ss = (s < 10 ? '0' : '') + s;
            return h > 0 ? h + ':' + mm + ':' + ss : mm + ':' + ss;
        }

        function hide() {
            state.visible = false;
            state.pendingTime = -1;
            state.appliedTime = -1;
            state.lastX = -1e9;
            box.style.display = 'none';
        }

        function showBox(x, time) {
            state.visible = true;
            box.classList.add('loading');
            state.timeLabel.textContent = formatTime(time);
            box.style.display = 'block';
            var rect = box.getBoundingClientRect();
            var px = Math.max(rect.width / 2 + 4, Math.min(window.innerWidth - rect.width / 2 - 4, x));
            box.style.left = Math.round(px) + 'px';
            var barTop = art.template.$progress
                ? art.template.$progress.getBoundingClientRect().top
                : art.template.$player.getBoundingClientRect().bottom - 60;
            box.style.top = Math.max(4, Math.round(barTop - rect.height - 8)) + 'px';
        }

        var pumpTimer = null;
        function pump() {
            if (pumpTimer) return;
            pumpTimer = setInterval(function () {
                pumpTimer = null;
                if (state.destroyed || !state.visible) return;
                if (state.pendingTime < 0 || state.pendingTime === state.appliedTime) return;
                var t = state.pendingTime;
                var dur = Number.isFinite(video.duration) ? video.duration : 0;
                if (dur > 0) t = Math.min(t, Math.max(0.05, dur - 0.1));
                state.appliedTime = state.pendingTime;
                try {
                    video.currentTime = t;
                } catch (e) { /* ignore */ }
            }, 120);
        }

        function requestPreview(timeSec, clientX) {
            if (state.destroyed || !state.url) return;
            var nowMs = Date.now();
            if (Math.abs(clientX - state.lastX) < HOVER_HYSTERESIS_PX && nowMs - state.lastRequestAt < MIN_REQUEST_GAP_MS) {
                showBox(clientX, state.pendingTime < 0 ? timeSec : state.pendingTime);
                return;
            }
            state.lastX = clientX;
            state.lastRequestAt = nowMs;
            state.pendingTime = timeSec;
            showBox(clientX, timeSec);
            pump();
        }

        function onSeeked() {
            if (!state.visible || video.readyState < 2) return;
            try {
                state.ctx.drawImage(video, 0, 0, CANVAS_W, CANVAS_H);
                state.frameOk = true;
                box.classList.remove('loading');
            } catch (e) { /* 跨域污染等，忽略 */ }
        }
        video.addEventListener('seeked', onSeeked);
        video.addEventListener('loadeddata', onSeeked);

        // ---- 挂接 ArtPlayer 进度条 ----
        var $progress = art.template.$progress;
        if (!$progress) return null;

        function posToTime(clientX) {
            var rect = $progress.getBoundingClientRect();
            var ratio = Math.min(1, Math.max(0, (clientX - rect.left) / rect.width));
            var dur = art.duration || 0;
            return ratio * dur;
        }

        function onMove(e) {
            if (state.destroyed || !art.duration) return;
            requestPreview(posToTime(e.clientX), e.clientX);
        }

        art.events.proxy($progress, 'mousemove', onMove);
        art.events.proxy($progress, 'mouseenter', onMove);
        art.events.proxy(document, 'mousemove', function (e) {
            if (!state.visible) return;
            var rect = $progress.getBoundingClientRect();
            if (e.clientY < rect.top - 90 || e.clientY > rect.bottom + 20 ||
                e.clientX < rect.left - 40 || e.clientX > rect.right + 40) {
                hide();
            }
        });
        art.on('video:ended', hide);
        art.on('destroy', destroy);

        function setUrl(url) {
            if (state.destroyed) return;
            if (state.url === url) return;
            state.url = url;
            state.pendingTime = -1;
            state.appliedTime = -1;
            state.frameOk = false;
            hls.stopLoad();
            hls.destroy();
            hls = new Hls({
                autoStartLoad: false,
                maxBufferLength: IDEAL_BUFFER_SEC,
                maxMaxBufferLength: IDEAL_BUFFER_SEC,
                maxBufferSize: 8 * 1000 * 1000,
                backBufferLength: 0,
                enableWorker: false,
                lowLatencyMode: false,
            });
            state.hls = hls;
            hls.on(Hls.Events.MEDIA_ATTACHED, function () {
                hls.loadSource(url);
            });
            hls.attachMedia(video);
            hls.on(Hls.Events.MANIFEST_PARSED, function () {
                hls.startLoad(-1);
            });
        }

        function destroy() {
            if (state.destroyed) return;
            state.destroyed = true;
            hide();
            if (pumpTimer) { clearInterval(pumpTimer); pumpTimer = null; }
            try { hls.destroy(); } catch (e) { /* ignore */ }
            video.remove();
            box.remove();
            css.remove();
        }

        return {
            setUrl: setUrl,
            requestPreview: requestPreview,
            cancel: hide,
            destroy: destroy,
        };
    }

    window.LibretvSeekPreview = { create: createSeekPreview };
})();
