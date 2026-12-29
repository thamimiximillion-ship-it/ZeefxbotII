self.addEventListener('install',e=>e.waitUntil(caches.open('v1').then(c=>c.add('/'))));
self.addEventListener('fetch',e=>{if(new URL(e.request.url).pathname=='/')e.respondWith(fetch(e.request).catch(()=>caches.match('/')))});
