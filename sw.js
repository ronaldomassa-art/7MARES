/* Mares de Motim: permite instalar e jogar sem internet. Com internet, busca sempre a versão mais nova. */
const CACHE = 'mares-1.6.0', FILES = ['./', 'index.html', 'estilo.css', 'mundo.js', 'jogo.js', 'manifest.json', 'icone-192.png', 'icone-512.png'];
self.addEventListener('install', e => { e.waitUntil(caches.open(CACHE).then(c => c.addAll(FILES)).then(() => self.skipWaiting())); });
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(k => Promise.all(k.filter(n => n !== CACHE).map(n => caches.delete(n)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', e => {
  const q = e.request, u = new URL(q.url); if (q.method !== 'GET') return; const own = u.origin === location.origin, font = /(^|\.)(googleapis|gstatic)\.com$/.test(u.hostname); if (!own && !font) return;
  const net = () => fetch(q, own ? { cache: 'no-cache' } : undefined).then(r => { if (r.ok || r.type === 'opaque') { const c = r.clone(); caches.open(CACHE).then(k => k.put(q, c)); } return r; });
  e.respondWith(font ? caches.match(q).then(r => r || net()) : net().catch(() => caches.match(q, { ignoreSearch: true }).then(r => r || (q.mode === 'navigate' ? caches.match('index.html') : Response.error()))));
});
