const CUSTOMER_SITES = {
    qiqi: {
        api: 'https://ty.tyyszy5.com/api.php/provide/vod',
        name: '天涯资源',
    }
};

// 调用全局方法合并
if (window.extendAPISites) {
    window.extendAPISites(CUSTOMER_SITES);
} else {
    console.error("错误：请先加载 config.js！");
}
