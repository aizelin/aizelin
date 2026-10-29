// Aizelin Lab : langue de la page, français ou anglais.  Chaque texte du code est écrit dans les deux langues là
// où il sert, L(fr, en) ; le texte fixe de index.html porte sa traduction dans des attributs data-en (contenu),
// data-en-title, data-en-label (aria-label, ou libellé d'un optgroup) et data-en-ph (placeholder).  Changer de
// langue recharge la page, à la même position de la même trace.
"use strict";

const LANG = (() => {
  try { const h = location.hash.slice(1); if (h === "en" || h === "fr") return h; } catch (e) { /* pas de page */ }
  try { const s = localStorage.getItem("aizelin-lang"); if (s === "en" || s === "fr") return s; } catch (e) { /* stockage indisponible */ }
  try { return /^fr\b/i.test(navigator.language || "fr") ? "fr" : "en"; } catch (e) { return "fr"; }
})();
const LOCALE = LANG === "en" ? "en-US" : "fr-FR";
function L(fr, en) { return LANG === "en" ? en : fr; }
// nombre entier dans la langue de la page ; décimal à n chiffres (virgule en français)
function nf(x) { return x.toLocaleString(LOCALE); }
function df(x, n) { const s = x.toFixed(n); return LANG === "en" ? s : s.replace(".", ","); }

function translatePage() {
  document.documentElement.lang = LANG;
  document.querySelectorAll("#langseg button").forEach((b) => {
    b.setAttribute("aria-pressed", b.dataset.lang === LANG);
    b.onclick = () => setLang(b.dataset.lang);
  });
  if (LANG !== "en") return;
  document.querySelectorAll("[data-en]").forEach((e) => { e.innerHTML = e.dataset.en; });
  document.querySelectorAll("[data-en-title]").forEach((e) => { e.title = e.dataset.enTitle; });
  document.querySelectorAll("[data-en-label]").forEach((e) => {
    if (e.tagName === "OPTGROUP") e.label = e.dataset.enLabel; else e.setAttribute("aria-label", e.dataset.enLabel);
  });
  document.querySelectorAll("[data-en-ph]").forEach((e) => { e.placeholder = e.dataset.enPh; });
}
function setLang(l) {
  if (l === LANG) return;
  try { localStorage.setItem("aizelin-lang", l); } catch (e) { /* sans effet : l'ancre suffit */ }
  // position à reprendre après le rechargement (lab.js, init) : trace d'exemple et instruction
  try { if (typeof S !== "undefined" && S.T) sessionStorage.setItem("aizelin-pos", JSON.stringify({ name: S.name, k: S.k })); } catch (e) { /* sans effet */ }
  try { history.replaceState(null, "", "#" + l); } catch (e) { location.hash = l; }
  location.reload();
}
document.addEventListener("DOMContentLoaded", translatePage);
