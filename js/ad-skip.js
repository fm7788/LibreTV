/**
 * ad-skip.js — 基于 TS PTS 的切片广告检测与自动跳过（纯 JS，无依赖）
 * 移植自 dexterchock/101movies 的 TsPtsAdDetector.ts（AGPL-3.0）
 *
 * 原理：切片广告是拼进正片流的独立片段，其 MPEG-TS PTS 时间戳会突变
 * （广告 PTS 重置回 0~50s 区间，正片 PTS 延续数万秒）。解析每个分片的
 * 首个视频 PES PTS，当 [低PTS广告段] 被前后两个高PTS正片段包夹时确认广告
 * 区间，播放进入该区间时自动 seek 跳过。全部规则包夹验证，零误报设计。
 */
(function () {
    'use strict';

    var TS_PACKET_SIZE = 188;
    var TS_SYNC_BYTE = 0x47;
    var TS_MAX_SYNC_SCAN = 16384;
    var TS_MAX_PARSE_BYTES = 131072; // 128 KiB 前缀（首个视频 PES PTS 通常在 8 KiB 内）
    var TS_PTS_CLOCK = 90000;
    var TS_PTS_WRAP_TICKS = 8589934592; // 2^33
    var TS_PTS_WRAP_SEC = TS_PTS_WRAP_TICKS / TS_PTS_CLOCK; // ~95443.7s

    // 检测阈值（针对中插/后插切片广告，零误报取向）
    var MIN_MAIN_TIME_SEC = 25;
    var MIN_MAIN_PTS_SEC = 20;
    var AD_ENTRY_MAX_PTS_SEC = 15;
    var SEEK_AD_MAX_PTS_SEC = 48;
    var MIN_PTS_DROP_SEC = 20;
    var MAX_AD_DURATION_SEC = 55;
    var MAX_AD_SEGMENTS = 20;
    var RESUME_BACK_TOLERANCE_SEC = 3.5;
    var RESUME_FWD_TOLERANCE_SEC = 18.0;
    var CONTINUITY_TOLERANCE_SEC = 3.5;
    var MIN_RANGE_DURATION_SEC = 0.5;

    // 跳过与防循环参数
    var SKIP_EPSILON_SEC = 0.06;
    var SKIP_RETRY_EPSILON_SEC = 0.5;
    var PRE_BOUNDARY_LOOKAHEAD_SEC = 2.0;
    var PRE_BOUNDARY_LEAD_SEC = 0.03;
    var LOOP_WINDOW_MS = 1500;
    var LOOP_COOLDOWN_MS = 5000;

    /** 纯 JS MPEG-TS 解析：提取分片内首个视频 PES PTS（回退音频 PTS / PCR），单位秒 */
    function extractTsFirstPts(payload) {
        if (!(payload instanceof ArrayBuffer) || payload.byteLength < TS_PACKET_SIZE * 3) {
            return null;
        }
        var sliceLen = Math.min(payload.byteLength, TS_MAX_PARSE_BYTES);
        var bytes = new Uint8Array(payload, 0, sliceLen);
        var tsOff = -1;
        var limit = Math.min(bytes.length - TS_PACKET_SIZE * 2 - 1, TS_MAX_SYNC_SCAN);
        for (var o = 0; o <= limit; o++) {
            if (bytes[o] === TS_SYNC_BYTE &&
                bytes[o + TS_PACKET_SIZE] === TS_SYNC_BYTE &&
                bytes[o + TS_PACKET_SIZE * 2] === TS_SYNC_BYTE) {
                tsOff = o;
                break;
            }
        }
        if (tsOff < 0) return null;

        var pmtPids = [];
        var videoPids = [];
        var audioPids = [];
        var firstVideoPts = null;
        var firstAudioPts = null;
        var firstPcr = null;

        for (var off = tsOff; off + TS_PACKET_SIZE <= bytes.length; off += TS_PACKET_SIZE) {
            if (bytes[off] !== TS_SYNC_BYTE) break;
            var pktEnd = off + TS_PACKET_SIZE;
            var pusi = (bytes[off + 1] & 0x40) !== 0;
            var pid = ((bytes[off + 1] & 0x1f) << 8) | bytes[off + 2];
            var afc = (bytes[off + 3] >> 4) & 0x03;

            // Adaptation field PCR 回退
            if ((afc === 2 || afc === 3) && firstPcr === null) {
                var afLen = bytes[off + 4];
                if (afLen >= 7 && off + 12 <= bytes.length && (bytes[off + 5] & 0x10) !== 0) {
                    var p = off + 6;
                    var pcrBase =
                        bytes[p] * 33554432 +
                        bytes[p + 1] * 131072 +
                        bytes[p + 2] * 512 +
                        bytes[p + 3] * 2 +
                        ((bytes[p + 4] >> 7) & 1);
                    firstPcr = pcrBase / TS_PTS_CLOCK;
                }
            }

            if (afc === 2 || afc === 0) continue; // 无 payload
            var pos = off + 4;
            if (afc === 3) {
                pos = off + 5 + bytes[off + 4];
            }
            if (pos >= pktEnd) continue;

            // PAT (PID 0x0000)
            if (pid === 0x0000 && pusi && pos + 12 < pktEnd) {
                var ptr = bytes[pos];
                var t = pos + 1 + ptr;
                if (t + 8 < pktEnd && bytes[t] === 0x00) {
                    var secLen = ((bytes[t + 1] & 0x0f) << 8) | bytes[t + 2];
                    var end = Math.min(pktEnd, t + 3 + secLen - 4);
                    for (var i = t + 8; i + 4 <= end; i += 4) {
                        var progNum = (bytes[i] << 8) | bytes[i + 1];
                        var pmtPid = ((bytes[i + 2] & 0x1f) << 8) | bytes[i + 3];
                        if (progNum !== 0 && pmtPids.indexOf(pmtPid) === -1) {
                            pmtPids.push(pmtPid);
                        }
                    }
                }
                continue;
            }

            // PMT
            if (pmtPids.indexOf(pid) !== -1 && pusi && pos + 14 < pktEnd) {
                var ptr2 = bytes[pos];
                var t2 = pos + 1 + ptr2;
                if (t2 + 12 < pktEnd && bytes[t2] === 0x02) {
                    var secLen2 = ((bytes[t2 + 1] & 0x0f) << 8) | bytes[t2 + 2];
                    var progInfoLen = ((bytes[t2 + 10] & 0x0f) << 8) | bytes[t2 + 11];
                    var end2 = Math.min(pktEnd, t2 + 3 + secLen2 - 4);
                    var j = t2 + 12 + progInfoLen;
                    while (j + 5 <= end2) {
                        var st = bytes[j];
                        var elemPid = ((bytes[j + 1] & 0x1f) << 8) | bytes[j + 2];
                        var esInfoLen = ((bytes[j + 3] & 0x0f) << 8) | bytes[j + 4];
                        if (st === 0x1b || st === 0x24 || st === 0x02) {
                            if (videoPids.indexOf(elemPid) === -1) videoPids.push(elemPid);
                        } else if (
                            st === 0x0f || st === 0x11 || st === 0x03 || st === 0x04 || st === 0x81
                        ) {
                            if (audioPids.indexOf(elemPid) === -1) audioPids.push(elemPid);
                        }
                        j += 5 + esInfoLen;
                    }
                }
                continue;
            }

            // PES 头 PTS 提取
            if (
                pusi && pos + 14 <= pktEnd &&
                bytes[pos] === 0x00 && bytes[pos + 1] === 0x00 && bytes[pos + 2] === 0x01
            ) {
                var streamId = bytes[pos + 3];
                var isVideo = (streamId >= 0xe0 && streamId <= 0xef) || videoPids.indexOf(pid) !== -1;
                var isAudio = (streamId >= 0xc0 && streamId <= 0xdf) || audioPids.indexOf(pid) !== -1;
                var ptsDtsFlags = (bytes[pos + 7] >> 6) & 0x03;
                if ((ptsDtsFlags === 2 || ptsDtsFlags === 3) && (isVideo || isAudio)) {
                    var pp = pos + 9;
                    if (
                        (bytes[pp] & 0x01) === 1 &&
                        (bytes[pp + 2] & 0x01) === 1 &&
                        (bytes[pp + 4] & 0x01) === 1
                    ) {
                        var pts33 =
                            ((bytes[pp] >> 1) & 0x07) * 1073741824 +
                            bytes[pp + 1] * 4194304 +
                            ((bytes[pp + 2] >> 1) & 0x7f) * 32768 +
                            bytes[pp + 3] * 128 +
                            ((bytes[pp + 4] >> 1) & 0x7f);
                        var sec = pts33 / TS_PTS_CLOCK;
                        if (isVideo && firstVideoPts === null) firstVideoPts = sec;
                        if (isAudio && firstAudioPts === null) firstAudioPts = sec;
                    }
                }
            }

            if (firstVideoPts !== null) break;
        }

        return firstVideoPts !== null ? firstVideoPts : (firstAudioPts !== null ? firstAudioPts : firstPcr);
    }

    /** 把 hls.js 归一化的 initPTS 还原为原始 33-bit PTS 秒（AES-128 加密流场景回退用） */
    function unwrapInitPtsToRawSec(initPTS, fragStartSec, timescale) {
        if (
            timescale !== TS_PTS_CLOCK ||
            !Number.isFinite(initPTS) ||
            !Number.isFinite(fragStartSec) ||
            fragStartSec < 0
        ) {
            return null;
        }
        var shifted = initPTS + Math.round(fragStartSec * TS_PTS_CLOCK);
        var rawTicks = ((shifted % TS_PTS_WRAP_TICKS) + TS_PTS_WRAP_TICKS) % TS_PTS_WRAP_TICKS;
        return rawTicks / TS_PTS_CLOCK;
    }

    function createTsPtsAdDetector(options) {
        var video = options.video;
        var getHls = options.getHls;
        var isInitialSeekPending = options.isInitialSeekPending;

        var levels = new Map(); // level -> state
        var skipAttempts = new Map();
        var destroyed = false;
        var lastSafeTime = -1;
        var isInternalSkip = false;
        var internalSkipTimer = null;
        var clearInternalSeekListener = null;
        var boundaryTimer = null;

        function getOrCreateLevelState(level) {
            var state = levels.get(level);
            if (!state) {
                state = {
                    frags: new Map(),
                    initPtsByCc: new Map(),
                    tsCount: 0,
                    mainOffset: null,
                    confirmed: [],
                };
                levels.set(level, state);
            }
            return state;
        }

        function getLevelDetails(level) {
            var hls = getHls();
            return hls && Array.isArray(hls.levels) ? (hls.levels[level] && hls.levels[level].details) || null : null;
        }

        function findPlaylistFragment(details, sn) {
            if (!details || !Array.isArray(details.fragments)) return null;
            var frags = details.fragments;
            var startSN = typeof details.startSN === 'number' ? details.startSN : 0;
            var idx = sn - startSN;
            if (idx >= 0 && idx < frags.length && frags[idx] && frags[idx].sn === sn) {
                return frags[idx];
            }
            for (var i = 0; i < frags.length; i++) {
                if (frags[i] && frags[i].sn === sn) return frags[i];
            }
            return null;
        }

        function getEntryOrSameCcEstimate(levelState, level, sn) {
            var exact = levelState.frags.get(sn);
            if (exact) return exact;
            if (levelState.tsCount > 0 || levelState.initPtsByCc.size === 0) return null;
            var details = getLevelDetails(level);
            var pf = findPlaylistFragment(details, sn);
            if (!pf) return null;
            var cc = typeof pf.cc === 'number' ? pf.cc : 0;
            var anchor = levelState.initPtsByCc.get(cc);
            if (!anchor) return null;
            var start = Number(pf.start);
            var duration = Number(pf.duration);
            if (!Number.isFinite(start) || start < 0 || !Number.isFinite(duration) || duration <= 0) {
                return null;
            }
            return {
                sn: sn, level: level, cc: cc, start: start, duration: duration,
                rawPts: anchor.rawPts + (start - anchor.start), source: 'initPts',
            };
        }

        function isSnInConfirmedRange(levelState, sn) {
            for (var i = 0; i < levelState.confirmed.length; i++) {
                var r = levelState.confirmed[i];
                if (sn >= r.startSn && sn <= r.endSn) return true;
            }
            return false;
        }

        function updateMainOffsetFromPair(levelState, a, b) {
            if (b.sn !== a.sn + 1) return;
            if (b.start < MIN_MAIN_TIME_SEC || b.rawPts < MIN_MAIN_PTS_SEC) return;
            if (a.rawPts >= TS_PTS_WRAP_SEC - 100 || b.rawPts >= TS_PTS_WRAP_SEC - 100) return;
            if (isSnInConfirmedRange(levelState, a.sn) || isSnInConfirmedRange(levelState, b.sn)) return;
            var ptsDelta = b.rawPts - a.rawPts;
            if (Math.abs(ptsDelta - a.duration) > CONTINUITY_TOLERANCE_SEC) return;

            var candidateOffset = b.rawPts - b.start;
            if (levelState.mainOffset !== null) {
                if (b.rawPts <= SEEK_AD_MAX_PTS_SEC && Math.abs(candidateOffset - levelState.mainOffset) > 60) {
                    return;
                }
            } else if (b.start >= 60 && b.rawPts <= SEEK_AD_MAX_PTS_SEC && b.rawPts < b.start - 30) {
                return;
            }
            levelState.mainOffset = candidateOffset;
        }

        function upsertConfirmedRange(levelState, next) {
            for (var i = 0; i < levelState.confirmed.length; i++) {
                var cur = levelState.confirmed[i];
                if (
                    cur.level === next.level &&
                    (cur.resumeSn === next.resumeSn ||
                        (next.startSn <= cur.endSn + 1 && next.endSn >= cur.startSn - 1))
                ) {
                    var ms = Math.min, me = Math.max;
                    cur.startSn = ms(cur.startSn, next.startSn);
                    cur.endSn = me(cur.endSn, next.endSn);
                    cur.resumeSn = me(cur.resumeSn, next.resumeSn);
                    cur.startTime = ms(cur.startTime, next.startTime);
                    cur.endTime = me(cur.endTime, next.endTime);
                    return true;
                }
            }
            levelState.confirmed.push(next);
            levelState.confirmed.sort(function (a, b) { return a.startTime - b.startTime; });
            return true;
        }

        function tryDetectEndingAt(levelState, level, postSn) {
            var postAd = getEntryOrSameCcEstimate(levelState, level, postSn);
            if (!postAd) return false;
            if (postAd.rawPts < MIN_MAIN_PTS_SEC || postAd.rawPts >= TS_PTS_WRAP_SEC - 100) {
                return false;
            }

            var startSn = -1;
            var endSn = postSn - 1;
            var segCount = 0;
            var totalDur = 0;

            for (var k = postSn - 1; k >= Math.max(0, postSn - MAX_AD_SEGMENTS); k--) {
                var seg = getEntryOrSameCcEstimate(levelState, level, k);
                if (!seg) break;
                if (seg.start < MIN_MAIN_TIME_SEC) break;
                if (seg.rawPts > SEEK_AD_MAX_PTS_SEC) break;
                if (postAd.rawPts - seg.rawPts < MIN_PTS_DROP_SEC) break;

                totalDur += seg.duration;
                if (totalDur > MAX_AD_DURATION_SEC) return false;
                startSn = k;
                segCount++;
            }

            if (segCount < 1 || totalDur <= 0 || totalDur > MAX_AD_DURATION_SEC) {
                return false;
            }

            var firstAd = getEntryOrSameCcEstimate(levelState, level, startSn);
            if (!firstAd) return false;

            var preAd = startSn > 0 ? getEntryOrSameCcEstimate(levelState, level, startSn - 1) : null;

            if (preAd) {
                // 规则1：preAd -> 广告段 -> postAd 完整包夹（零误报主规则）
                if (preAd.start < MIN_MAIN_TIME_SEC ||
                    preAd.rawPts < MIN_MAIN_PTS_SEC ||
                    preAd.rawPts >= TS_PTS_WRAP_SEC - 100) {
                    return false;
                }
                if (firstAd.rawPts > AD_ENTRY_MAX_PTS_SEC ||
                    preAd.rawPts - firstAd.rawPts < MIN_PTS_DROP_SEC) {
                    return false;
                }
                var preAdEndPts = preAd.rawPts + preAd.duration;
                if (postAd.rawPts < preAdEndPts - RESUME_BACK_TOLERANCE_SEC ||
                    postAd.rawPts > preAdEndPts + RESUME_FWD_TOLERANCE_SEC) {
                    return false;
                }
                return upsertConfirmedRange(levelState, {
                    level: level, startSn: startSn, endSn: endSn, resumeSn: postSn,
                    startTime: firstAd.start, endTime: postAd.start,
                });
            }

            // 规则2：直接拖入广告段时的恢复检测（preAd 尚未加载）
            var adStartsLow =
                firstAd.rawPts <= AD_ENTRY_MAX_PTS_SEC ||
                (firstAd.rawPts <= SEEK_AD_MAX_PTS_SEC && firstAd.rawPts < firstAd.start - 30);
            if (!adStartsLow) return false;

            var postOffset = postAd.rawPts - postAd.start;
            var postConfirmed = false;
            if (levelState.mainOffset !== null) {
                if (postOffset <= levelState.mainOffset + 15 &&
                    postOffset >= levelState.mainOffset - 180) {
                    postConfirmed = true;
                }
            } else if (
                postAd.start >= 45 &&
                postAd.rawPts >= Math.max(MIN_MAIN_PTS_SEC, postAd.start - Math.min(300, Math.max(60, postAd.start * 0.35))) &&
                postAd.rawPts <= postAd.start + 60
            ) {
                var postNext = getEntryOrSameCcEstimate(levelState, level, postSn + 1);
                if (postNext &&
                    Math.abs(postNext.rawPts - postAd.rawPts - postAd.duration) <= CONTINUITY_TOLERANCE_SEC) {
                    postConfirmed = true;
                }
            }

            if (!postConfirmed) return false;

            return upsertConfirmedRange(levelState, {
                level: level, startSn: startSn, endSn: endSn, resumeSn: postSn,
                startTime: firstAd.start, endTime: postAd.start,
            });
        }

        function recordFragPts(entry) {
            if (destroyed) return;
            var hls = getHls();
            var details = getLevelDetails(entry.level);
            if (details && details.live === true) return; // 直播流不检测

            var levelState = getOrCreateLevelState(entry.level);
            var prevExisting = levelState.frags.get(entry.sn);
            if (prevExisting && prevExisting.source === 'ts' && entry.source === 'initPts') {
                return;
            }
            if (entry.source === 'ts' && (!prevExisting || prevExisting.source !== 'ts')) {
                levelState.tsCount++;
            }
            if (entry.source === 'initPts' && !levelState.initPtsByCc.has(entry.cc)) {
                levelState.initPtsByCc.set(entry.cc, entry);
            }
            levelState.frags.set(entry.sn, entry);

            var prevNeighbor = getEntryOrSameCcEstimate(levelState, entry.level, entry.sn - 1);
            if (prevNeighbor) updateMainOffsetFromPair(levelState, prevNeighbor, entry);
            var nextNeighbor = getEntryOrSameCcEstimate(levelState, entry.level, entry.sn + 1);
            if (nextNeighbor) updateMainOffsetFromPair(levelState, entry, nextNeighbor);

            var detectedNew = false;
            if (tryDetectEndingAt(levelState, entry.level, entry.sn)) detectedNew = true;
            if (entry.sn > 0 && tryDetectEndingAt(levelState, entry.level, entry.sn - 1)) detectedNew = true;
            for (var candPostSn = entry.sn + 1; candPostSn <= entry.sn + MAX_AD_SEGMENTS + 1; candPostSn++) {
                if (tryDetectEndingAt(levelState, entry.level, candPostSn)) detectedNew = true;
            }

            if (detectedNew && hls) checkAndSkip('detected');
        }

        function clearBoundaryTimer() {
            if (boundaryTimer !== null) {
                clearTimeout(boundaryTimer);
                boundaryTimer = null;
            }
        }

        function clearInternalSkipTimer() {
            if (clearInternalSeekListener !== null) {
                clearInternalSeekListener();
                clearInternalSeekListener = null;
            }
            if (internalSkipTimer !== null) {
                clearTimeout(internalSkipTimer);
                internalSkipTimer = null;
            }
        }

        function resolveLiveBounds(range) {
            var details = getLevelDetails(range.level);
            var startFrag = findPlaylistFragment(details, range.startSn);
            var resumeFrag = findPlaylistFragment(details, range.resumeSn);
            var start = (startFrag && Number.isFinite(startFrag.startPTS)) ? Number(startFrag.startPTS)
                : (startFrag && Number.isFinite(startFrag.start)) ? Number(startFrag.start) : range.startTime;
            var end = (resumeFrag && Number.isFinite(resumeFrag.startPTS)) ? Number(resumeFrag.startPTS)
                : (resumeFrag && Number.isFinite(resumeFrag.start)) ? Number(resumeFrag.start) : range.endTime;
            if (!Number.isFinite(start) || !Number.isFinite(end) || end - start < MIN_RANGE_DURATION_SEC) {
                return null;
            }
            return { start: start, end: end };
        }

        function getActiveRangesSorted() {
            var out = [];
            var hls = getHls();
            var currentLevel = (hls && typeof hls.currentLevel === 'number' && hls.currentLevel >= 0)
                ? hls.currentLevel : null;

            levels.forEach(function (state, lvl) {
                if (currentLevel !== null && levels.size > 1 && lvl !== currentLevel) return;
                for (var i = 0; i < state.confirmed.length; i++) {
                    var bounds = resolveLiveBounds(state.confirmed[i]);
                    if (bounds) out.push({ range: state.confirmed[i], bounds: bounds });
                }
            });

            out.sort(function (a, b) { return a.bounds.start - b.bounds.start; });
            return out;
        }

        function applyProgrammaticSeek(targetSec) {
            clearInternalSkipTimer();
            isInternalSkip = true;
            lastSafeTime = targetSec;
            try {
                video.currentTime = targetSec;
            } catch (e) {
                isInternalSkip = false;
                return;
            }
            var done = function () {
                clearInternalSkipTimer();
                isInternalSkip = false;
                checkAndSkip('timeupdate');
            };
            clearInternalSeekListener = function () {
                video.removeEventListener('seeked', done);
            };
            video.addEventListener('seeked', done, { once: true });
            internalSkipTimer = setTimeout(function () {
                clearInternalSkipTimer();
                isInternalSkip = false;
            }, 300);
        }

        function checkAndSkip(trigger) {
            clearBoundaryTimer();
            if (destroyed) return;
            if (trigger === 'seek' && isInternalSkip) return;
            if (isInitialSeekPending && isInitialSeekPending()) return;
            if (video.readyState < 1 || !Number.isFinite(video.currentTime)) return;

            var now = video.currentTime;
            var active = getActiveRangesSorted();
            if (active.length === 0) {
                if (!video.seeking) lastSafeTime = now;
                return;
            }

            for (var i = 0; i < active.length; i++) {
                var range = active[i].range;
                var bounds = active[i].bounds;
                if (now >= bounds.start - 0.05 && now < bounds.end - 0.25) {
                    // 手动向后回拖到广告区间的处理：回退到广告前，而不是弹回广告后
                    if (trigger === 'seek' && lastSafeTime >= bounds.end - 0.5) {
                        var intoAd = Math.max(0.5, bounds.end - now);
                        var rewindTarget = Math.max(0, Math.min(bounds.start - 0.5, bounds.start - intoAd));
                        if (rewindTarget < now - 0.1) applyProgrammaticSeek(rewindTarget);
                        return;
                    }

                    var key = range.level + ':' + range.startSn + ':' + range.resumeSn;
                    var nowMs = Date.now();
                    var rec = skipAttempts.get(key);
                    if (rec && nowMs < rec.suppressedUntilMs) return;
                    if (!rec || nowMs - rec.lastAtMs > LOOP_WINDOW_MS) {
                        rec = { count: 0, firstAtMs: nowMs, lastAtMs: nowMs, suppressedUntilMs: 0 };
                    }
                    rec.count++;
                    rec.lastAtMs = nowMs;
                    if (rec.count > 2) {
                        rec.suppressedUntilMs = nowMs + LOOP_COOLDOWN_MS;
                        skipAttempts.set(key, rec);
                        return;
                    }
                    skipAttempts.set(key, rec);

                    var eps = rec.count === 1 ? SKIP_EPSILON_SEC : SKIP_RETRY_EPSILON_SEC;
                    var target = bounds.end + eps;
                    var dur = video.duration;
                    if (Number.isFinite(dur) && dur > 0) {
                        target = Math.min(target, Math.max(0, dur - 0.1));
                    }
                    if (target > now + 0.15) applyProgrammaticSeek(target);
                    return;
                }
            }

            if (!video.seeking) lastSafeTime = now;

            // 广告边界前的精确定时器，避免广告首帧/首声泄漏
            if (!video.paused && !video.seeking && video.readyState >= 2) {
                var nearestStart = Infinity;
                for (var n = 0; n < active.length; n++) {
                    var s = active[n].bounds.start;
                    if (s > now && s - now <= PRE_BOUNDARY_LOOKAHEAD_SEC && s < nearestStart) {
                        nearestStart = s;
                    }
                }
                if (nearestStart < Infinity) {
                    var rate = (video.playbackRate > 0 && Number.isFinite(video.playbackRate)) ? video.playbackRate : 1;
                    var delayMs = Math.max(12, Math.floor(((nearestStart - now - PRE_BOUNDARY_LEAD_SEC) / rate) * 1000));
                    boundaryTimer = setTimeout(function () {
                        boundaryTimer = null;
                        checkAndSkip('timer');
                    }, delayMs);
                }
            }
        }

        function validateFrag(frag) {
            if (destroyed || !frag) return null;
            if (frag.type && frag.type !== 'main') return null;
            var sn = frag.sn;
            var level = typeof frag.level === 'number' ? frag.level : 0;
            var cc = typeof frag.cc === 'number' ? frag.cc : 0;
            var start = Number(frag.start);
            var duration = Number(frag.duration);
            if (
                typeof sn !== 'number' || !Number.isFinite(sn) || sn < 0 ||
                !Number.isFinite(start) || start < 0 ||
                !Number.isFinite(duration) || duration <= 0
            ) {
                return null;
            }
            return { sn: sn, level: level, cc: cc, start: start, duration: duration };
        }

        return {
            onFragPayload: function (frag, payload) {
                var info = validateFrag(frag);
                if (!info) return;
                var existing = levels.get(info.level);
                if (existing && existing.frags.get(info.sn) && existing.frags.get(info.sn).source === 'ts') return;
                var rawPts = extractTsFirstPts(payload);
                if (rawPts === null || !Number.isFinite(rawPts)) return;
                recordFragPts({
                    sn: info.sn, level: info.level, cc: info.cc,
                    start: info.start, duration: info.duration, rawPts: rawPts, source: 'ts',
                });
            },

            onInitPtsFound: function (frag, initPTS, timescale) {
                var info = validateFrag(frag);
                if (!info) return;
                var existing = levels.get(info.level);
                if (existing && existing.frags.get(info.sn) && existing.frags.get(info.sn).source === 'ts') return;
                var rawPts = unwrapInitPtsToRawSec(initPTS, info.start, timescale);
                if (rawPts === null || !Number.isFinite(rawPts)) return;
                recordFragPts({
                    sn: info.sn, level: info.level, cc: info.cc,
                    start: info.start, duration: info.duration, rawPts: rawPts, source: 'initPts',
                });
            },

            onFragBuffered: function () { checkAndSkip('detected'); },
            onTimeUpdate: function () { checkAndSkip('timeupdate'); },
            onSeek: function () { checkAndSkip('seek'); },
            onPlaybackStateChange: function () { checkAndSkip('timeupdate'); },

            getConfirmedRanges: function () {
                var out = [];
                levels.forEach(function (state) {
                    for (var i = 0; i < state.confirmed.length; i++) {
                        out.push(Object.assign({}, state.confirmed[i]));
                    }
                });
                out.sort(function (a, b) { return a.startTime - b.startTime; });
                return out;
            },

            reset: function () {
                clearBoundaryTimer();
                clearInternalSkipTimer();
                isInternalSkip = false;
                lastSafeTime = -1;
                levels.clear();
                skipAttempts.clear();
            },

            destroy: function () {
                if (destroyed) return;
                destroyed = true;
                this.reset();
            },
        };
    }

    window.AdSkipDetector = {
        extractTsFirstPts: extractTsFirstPts,
        unwrapInitPtsToRawSec: unwrapInitPtsToRawSec,
        createTsPtsAdDetector: createTsPtsAdDetector,
    };
})();
