// Corridas — service worker do PWA (um app só).
// Rede primeiro: tela sempre atualizada, sem piscar versão velha.
// Cache só como reserva se a internet cair. APIs nunca entram no cache.
const CACHE = "corridas-v21-pwa-instalar";
const RESERVA = ["/", "/manifest.json", "/static/icons/icon-192.png", "/static/icons/icon-512.png"];
self.addEventListener("install", ev => {
  // Um arquivo da reserva falhando nao pode matar a instalacao do app:
  // guarda o que der, um por um, e ativa do mesmo jeito.
  ev.waitUntil(
    caches.open(CACHE)
      .then(c => Promise.all(RESERVA.map(u => c.add(u).catch(() => {}))))
      .then(() => self.skipWaiting())
  );
});
self.addEventListener("activate", ev => {
  ev.waitUntil(
    caches.keys()
      .then(chaves => Promise.all(chaves.filter(k => k !== CACHE).map(k => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});
self.addEventListener("fetch", ev => {
  const url = new URL(ev.request.url);
  if (ev.request.method !== "GET" || url.pathname.startsWith("/api/") || url.pathname.startsWith("/foto-")) return;
  ev.respondWith(
    fetch(ev.request)
      .then(resp => {
        if (resp.ok && url.origin === location.origin) {
          const copia = resp.clone();
          caches.open(CACHE).then(c => c.put(ev.request, copia));
        }
        return resp;
      })
      .catch(() => caches.match(ev.request).then(r => r || caches.match("/")))
  );
});
self.addEventListener("push", ev => {
  let dados = {};
  try { dados = ev.data ? ev.data.json() : {}; } catch (e) { dados = {corpo: ev.data && ev.data.text()}; }
  ev.waitUntil(self.registration.showNotification(dados.titulo || "Corridas", {
    body: dados.corpo || "",
    icon: (dados.icone && dados.icone.startsWith("http")) ? dados.icone : "/static/icons/icon-192.png",
    badge: "/static/icons/icon-192.png",
    tag: dados.corrida_id ? "corrida-" + dados.corrida_id : "corridas",
    renotify: true, vibrate: [200, 100, 200],
    data: {url: dados.url || "/"}
  }));
});
self.addEventListener("notificationclick", ev => {
  ev.notification.close();
  const destino = (ev.notification.data && ev.notification.data.url) || "/";
  ev.waitUntil(self.clients.matchAll({type: "window", includeUncontrolled: true}).then(clientes => {
    for (const cliente of clientes) {
      if ("navigate" in cliente) { cliente.navigate(destino); return cliente.focus(); }
    }
    return self.clients.openWindow(destino);
  }));
});
