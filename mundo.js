/* Mares de Motim v3.1.0: mundo (relevo, regiões, cidades) e síntese de som. Roda na página e também como worker. */
'use strict';
/* ===== MUNDO: geração do terreno, marcos e cidades =====
   O mapa é FIXO (mesma semente sempre). Só os tesouros mudam. */
const W = 9600, H = 6400;            // tamanho da região em unidades de mundo
const TW = 1536, TH = 1024;          // resolução da grade do terreno
const UX = W / TW, UY = H / TH;

const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
const sstep = (a, b, v) => { v = clamp((v - a) / (b - a), 0, 1); return v * v * (3 - 2 * v); };
const TAU = Math.PI * 2;
const angd = (a, b) => { let d = (b - a) % TAU; if (d > Math.PI) d -= TAU; if (d < -Math.PI) d += TAU; return d; };
const hyp = (x, y) => Math.sqrt(x * x + y * y);
const rnd = (a = 1, b) => b === undefined ? Math.random() * a : a + Math.random() * (b - a);
const pick = a => a[Math.random() * a.length | 0];
function seeded(s) { return () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

function ih(x, y) { let n = Math.imul(x, 374761393) + Math.imul(y, 668265263) | 0; n = Math.imul(n ^ n >>> 13, 1274126177); return ((n ^ n >>> 16) >>> 0) / 4294967296; }
function vn(x, y) {
  const i = Math.floor(x), j = Math.floor(y), u = x - i, v = y - j;
  const a = u * u * (3 - 2 * u), b = v * v * (3 - 2 * v);
  const p = ih(i, j), q = ih(i + 1, j), r = ih(i, j + 1), s = ih(i + 1, j + 1);
  return p + (q - p) * a + (r - p) * b + (p - q - r + s) * a * b;
}
const fbm = (x, y) => vn(x, y) * .55 + vn(x * 2.1 + 9, y * 2.1 + 3) * .3 + vn(x * 4.3 + 5, y * 4.3 + 17) * .15;

/* ===== contexto da região atual (trocado ao cruzar de mar) ===== */
const N = TW * TH;
let REG = 0, LAND, CUT, MTN, VOLC, REEF, REGN, MARKS = [], CITY = [], SD, EL, VEG, TEXA, TEXB, NAV;
function regionName(x, y) { let b = '', d = 1e9; for (const r of REGN) { const q = hyp(x - r[1], y - r[2]); if (q < d) { d = q; b = r[0]; } } return b; }
const defR = r => { const d = RG[r]; LAND = d.LAND; CUT = d.CUT; MTN = d.MTN; VOLC = d.VOLC; REEF = d.REEF; REGN = d.SUB; };
function useCtx(c) { REG = c.r; defR(c.r); SD = c.SD; EL = c.EL; VEG = c.VEG; TEXA = c.TEXA; TEXB = c.TEXB; MARKS = c.MARKS; CITY = c.CITY; NAV = c.NAV; }
function capd(x, y, c) { const ax = c[0], ay = c[1], bx = c[2] - ax, by = c[3] - ay, px = x - ax, py = y - ay; const L = bx * bx + by * by; const t = L ? clamp((px * bx + py * by) / L, 0, 1) : 0; return hyp(px - bx * t, py - by * t); }

function landField(x, y) {
  const n1 = vn(x / 640 + 3, y / 640) - .5, n2 = vn(x / 640 + 31, y / 640 + 9) - .5, m1 = vn(x / 210, y / 210 + 5) - .5, m2 = vn(x / 210 + 8, y / 210) - .5, k = (vn(x / 85, y / 85) - .5) * 58 + (vn(x / 37 + 4, y / 37) - .5) * 24, u1 = (vn(x / 330 + 50, y / 330 + 2) - .5) * 230;
  let f = -900;
  for (const l of LAND) {
    const w = l[5], X = x + (n1 * 420 + m1 * 210) * w, Y = y + (n2 * 420 + m2 * 210) * w;
    const mx = Math.min(l[0], l[2]) - l[4] - 500, Mx = Math.max(l[0], l[2]) + l[4] + 620; if (X < mx || X > Mx) continue;
    const d = l[4] - capd(X, Y, l) + k * w + u1 * w * w; const h = Math.max(70 - Math.abs(d - f), 0) / 70; f = Math.max(d, f) + h * h * 17;
  }
  const cx = x + m1 * 150 + k * .5, cy = y + m2 * 150 - k * .5;
  for (const c of CUT) { const d = capd(cx, cy, c) - c[4]; if (d < f) f = d; }
  { const m = RG[REG].moon; if (m) { const a = hyp(x - m[0], y - m[1]) - m[2], b = m[5] - hyp(x - m[3], y - m[4]); const d = Math.max(a, b); if (d < f) f = d; } } // lago em meia-lua
  return f;
}

/* transformada de distância exata (Felzenszwalb) */
function edt(src) {
  const f = new Float32Array(TW), d = new Float32Array(TW), v = new Int32Array(TW), z = new Float32Array(TW + 1);
  const run = n => { let k = 0; v[0] = 0; z[0] = -1e20; z[1] = 1e20; for (let q = 1; q < n; q++) { let s; do { const r = v[k]; s = (f[q] + q * q - f[r] - r * r) / (2 * q - 2 * r); } while (s <= z[k] && --k > -1); k++; v[k] = q; z[k] = s; z[k + 1] = 1e20; } k = 0; for (let q = 0; q < n; q++) { while (z[k + 1] < q) k++; const r = v[k]; d[q] = (q - r) * (q - r) + f[r]; } };
  for (let x = 0; x < TW; x++) { for (let y = 0; y < TH; y++) f[y] = src[y * TW + x]; run(TH); for (let y = 0; y < TH; y++) src[y * TW + x] = d[y]; }
  for (let y = 0; y < TH; y++) { const o = y * TW; for (let x = 0; x < TW; x++) f[x] = src[o + x]; run(TW); for (let x = 0; x < TW; x++) src[o + x] = Math.sqrt(d[x]); }
  return src;
}
function blur(a) { const b = new Float32Array(N); for (let y = 0; y < TH; y++) for (let x = 0; x < TW; x++) { const l = x ? x - 1 : x, r = x < TW - 1 ? x + 1 : x; b[y * TW + x] = (a[y * TW + l] + 2 * a[y * TW + x] + a[y * TW + r]) / 4; } for (let y = 0; y < TH; y++) { const u = y ? y - 1 : y, d = y < TH - 1 ? y + 1 : y; for (let x = 0; x < TW; x++) a[y * TW + x] = (b[u * TW + x] + 2 * b[y * TW + x] + b[d * TW + x]) / 4; } }

function samp(A, x, y) { const u = clamp(x / UX - .5, 0, TW - 1.001), v = clamp(y / UY - .5, 0, TH - 1.001), i = u | 0, j = v | 0, a = u - i, b = v - j, o = j * TW + i; return (A[o] * (1 - a) + A[o + 1] * a) * (1 - b) + (A[o + TW] * (1 - a) + A[o + TW + 1] * a) * b; }
const sdAt = (x, y) => samp(SD, x, y), elAt = (x, y) => samp(EL, x, y), vegAt = (x, y) => samp(VEG, x, y);
function sdGrad(x, y) { const e = 9, gx = sdAt(x + e, y) - sdAt(x - e, y), gy = sdAt(x, y + e) - sdAt(x, y - e), l = hyp(gx, gy) || 1; return [gx / l, gy / l]; }

async function buildWorld(r, prog = () => { }, quick) {
  const tick = quick ? () => null : () => new Promise(r => setTimeout(r, 0)); REG = r; defR(r); SD = new Float32Array(N); EL = new Float32Array(N); VEG = new Float32Array(N); const DF = RG[r], sd0 = r * 37; // ruído próprio de cada região
  const hw = TW / 2, hh = TH / 2, F = new Float32Array(hw * hh);
  for (let y = 0; y < hh; y++) { for (let x = 0; x < hw; x++) F[y * hw + x] = landField((x + .5) * UX * 2, (y + .5) * UY * 2); if (y % 24 === 0) { prog(.05 + .5 * y / hh); await tick(); } }
  const A = new Float32Array(N), B = new Float32Array(N);
  for (let y = 0; y < TH; y++) for (let x = 0; x < TW; x++) {
    const u = clamp(x / 2 - .25, 0, hw - 1.001), v = clamp(y / 2 - .25, 0, hh - 1.001), i = u | 0, j = v | 0, a = u - i, b = v - j, o = j * hw + i;
    const f = (F[o] * (1 - a) + F[o + 1] * a) * (1 - b) + (F[o + hw] * (1 - a) + F[o + hw + 1] * a) * b;
    const k = y * TW + x, l = f > 0; A[k] = l ? 0 : 1e9; B[k] = l ? 1e9 : 0;
  }
  prog(.6); await tick(); edt(A); prog(.66); await tick(); edt(B); prog(.72); await tick();
  for (let i = 0; i < N; i++) SD[i] = (B[i] > 0 ? B[i] - .5 : -(A[i] - .5)) * UX;
  blur(SD); blur(SD); prog(.76); await tick();
  const vol = new Float32Array(N);
  for (let y = 0; y < TH; y++) {
    for (let x = 0; x < TW; x++) {
      const k = y * TW + x, s = SD[k]; const X = (x + .5) * UX, Y = (y + .5) * UY;
      if (s < 0) { let r = 0; if (s > -700) for (const q of REEF) r = Math.max(r, sstep(q[2], q[2] * .55, hyp(X - q[0], Y - q[1]))); VEG[k] = r * .9; continue; }
      let e = (fbm(X / 260, Y / 260) - .25) * .3 * sstep(0, 150, s);
      for (const m of MTN) { const d = capd(X, Y, m); if (d < m[4]) { const t = 1 - d / m[4], rg = 1 - Math.abs(vn(X / 120 + 7, Y / 120) * 2 - 1), r2 = 1 - Math.abs(vn(X / 48, Y / 48 + 3) * 2 - 1); e = Math.max(e, e * .4 + m[5] * Math.pow(t, 1.15) * (.62 + .36 * rg + .16 * r2) * sstep(0, m[4] < 100 ? 18 : 70, s)); } }
      EL[k] = clamp(e, 0, 1);
      let vo = 0; for (const q of VOLC) vo = Math.max(vo, sstep(q[2], q[2] * .5, hyp(X - q[0], Y - q[1]))); vol[k] = vo;
      const wet = r ? 0 : sstep(700, 200, hyp((X - 1300) * .6, Y - 4800)) * .35 + sstep(700, 200, hyp(X - 8400, Y - 3270)) * .25;
      VEG[k] = clamp(((fbm(X / 330 + 40 + sd0, Y / 330) - .42) * 3.4 + .25 + wet - vo * .35) * DF.tree + (DF.tree > 1 ? (DF.tree - 1) * .35 : 0), 0, 1) * sstep(26, 62, s) * sstep(.62, .4, e);
    }
    if (y % 128 === 0) { prog(.76 + .14 * y / TH); await tick(); }
  }
  blur(EL);
  TEXA = new Uint8Array(N * 4); TEXB = new Uint8Array(N * 4);
  for (let y = 0; y < TH; y++) for (let x = 0; x < TW; x++) {
    const k = y * TW + x, o = k * 4, s = SD[k], e = EL[k];
    TEXA[o] = clamp(.5 + .5 * s / (Math.abs(s) + 80), 0, 1) * 255;
    const l = x ? k - 1 : k, r = x < TW - 1 ? k + 1 : k, u = y ? k - TW : k, d = y < TH - 1 ? k + TW : k;
    TEXA[o + 1] = clamp(.5 + (EL[l] - EL[r]) * 5, 0, 1) * 255; TEXA[o + 2] = clamp(.5 + (EL[u] - EL[d]) * 5, 0, 1) * 255; TEXA[o + 3] = e * 255;
    let sh = 0; if (s > -60) for (let q = 1; q < 13; q++) { const X = x - q * 1.6 | 0, Y = y - q * 1.9 | 0; if (X < 0 || Y < 0) break; const h = EL[Y * TW + X] - e - q * .034; if (h > sh) sh = h; }
    TEXB[o] = VEG[k] * 255; TEXB[o + 1] = sstep(.36, .62, e + (vn(x / 5, y / 5) - .5) * .16) * 255; TEXB[o + 2] = vol[k] * 255; TEXB[o + 3] = 255 - clamp(sh * 6, 0, 1) * 190;
  }
  prog(.95); await tick();
  placeMarks(); buildNav(); placeCities(); prog(1); return { r, SD, EL, VEG, TEXA, TEXB, MARKS, CITY, NAV };
}

/* ===== MARCOS: o que o jogador usa para reconhecer o lugar ===== */
const MARKN = { arco: 'arco de pedra', dente: 'dente de pedra', baleia: 'ossada de baleia', circulo: 'círculo de pedras', piramide: 'pirâmide', arvore: 'árvore gigante', naufragio: 'naufrágio', farol: 'farol antigo', caveira: 'pedra da caveira', obelisco: 'obelisco', fonte: 'fonte colorida', palmas: 'palmeiras gêmeas', cruzes: 'cemitério', cabeca: 'cabeça de pedra', moinho: 'moinho', cristal: 'cristais', lotus: 'lago de lótus', poco: 'poço de tijolos' };
function spot(x, y, ok, R = 420) { for (let r = 0; r < R; r += 9) for (let i = 0, n = 1 + (r / 6 | 0); i < n; i++) { const a = i / n * TAU, X = x + Math.cos(a) * r, Y = y + Math.sin(a) * r; if (X > 60 && Y > 60 && X < W - 60 && Y < H - 60 && ok(X, Y)) return [X, Y]; } return [x, y]; }
function placeMarks() {
  const D = RG[REG]; if (D.MK) MARKS = D.MK.map(a => ({ t: a[0], x: a[1], y: a[2], s: ih(a[1], a[2]) }));
  else { MARKS = []; const q = seedR(900 + REG); let t = 0; while (MARKS.length < 38 && t++ < 9000) { const x = 200 + q() * (W - 400), y = 200 + q() * (H - 400), s = sdAt(x, y); if (s < 20 || elAt(x, y) > .4 || MARKS.some(m => hyp(m.x - x, m.y - y) < (t < 5000 ? 520 : 360))) continue; const T = D.mt[MARKS.length % D.mt.length]; MARKS.push({ t: T, x, y, s: q() }); } }
  for (const m of MARKS) {
    if (m.t === 'dente') continue;
    const beach = m.t === 'baleia' || m.t === 'naufragio' || m.t === 'arco' || m.t === 'palmas'; if (sdAt(m.x, m.y) > 14 && !RG[REG].MK && !beach) continue;
    [m.x, m.y] = spot(m.x, m.y, (x, y) => { const s = sdAt(x, y); return elAt(x, y) < .34 && (beach ? s > 14 && s < 44 : s > 48); });
  }
  // abre clareira em volta de cada marco
  for (const m of MARKS) { if (m.t === 'dente') continue; const R = 62; for (let y = (m.y - R) / UY | 0; y < (m.y + R) / UY; y++) for (let x = (m.x - R) / UX | 0; x < (m.x + R) / UX; x++) { const d = hyp((x + .5) * UX - m.x, (y + .5) * UY - m.y); if (d < R) { const k = y * TW + x; VEG[k] *= sstep(R * .62, R, d); if (SD[k] > 0) TEXB[k * 4] = VEG[k] * 255; } } }
}

/* ===== CIDADES ===== */
const NAT = { ENG: { n: 'Inglaterra', a: 'inglês', c: '#d8344a', d: '#8e1530' }, ESP: { n: 'Espanha', a: 'espanhol', c: '#f2b01e', d: '#b06c00' }, HOL: { n: 'Holanda', a: 'holandês', c: '#f0742a', d: '#a8420c' }, FRA: { n: 'França', a: 'francês', c: '#3f7be0', d: '#1d4596' }, EU: { n: 'Você', a: 'seu', c: '#12a594', d: '#0a6b60' }, PIR: { n: 'Piratas', a: 'pirata', c: '#35313d', d: '#15131a' } };
const NK = ['ENG', 'ESP', 'HOL', 'FRA'];
const seaNear = (x, y) => { for (let j = -3; j < 4; j++) for (let i = -3; i < 4; i++) { const X = (x / NC | 0) + i, Y = (y / NC | 0) + j; if (X > 0 && Y > 0 && X < NX && Y < NY && NAV[Y * NX + X]) return true; } return false; };
const isPort = c => c.size > 1;
function placeCities() {
  CITY = ALLC.filter(c => c.r === REG).map(c => Object.assign({ x: c.hx || 0, y: c.hy || 0 }, c));
  for (const c of CITY) {
    [c.x, c.y] = spot(c.x, c.y, (x, y) => { const s = sdAt(x, y); if (s < 44 || s > 56 || elAt(x, y) > .3) return false; const g = sdGrad(x, y); for (let d = 100; d <= 180; d += 40) if (sdAt(x - g[0] * d, y - g[1] * d) > -Math.min(d - 60, 42)) return false; if (!seaNear(x - g[0] * 138, y - g[1] * 138)) return false; return !CITY.some(o => o !== c && o.dx !== undefined && hyp(o.x - x, o.y - y) < 400) && !MARKS.some(m => hyp(m.x - x, m.y - y) < 185); }, 300);
    const g = sdGrad(c.x, c.y); c.a = Math.atan2(-g[1], -g[0]); // direção do mar
    c.dx = c.x + Math.cos(c.a) * 138; c.dy = c.y + Math.sin(c.a) * 138;
    const R = 122; for (let y = Math.max(0, (c.y - R) / UY | 0); y < (c.y + R) / UY; y++) for (let x = Math.max(0, (c.x - R) / UX | 0); x < (c.x + R) / UX; x++) { const d = hyp((x + .5) * UX - c.x, (y + .5) * UY - c.y); if (d < R) { const k = y * TW + x; if (SD[k] > 0) { VEG[k] *= sstep(R * .72, R, d); TEXB[k * 4] = VEG[k] * 255; } } }
  }
}

/* ===== ROTAS (A*) ===== */
const NC = 50, NX = W / NC, NY = H / NC;
function buildNav() { NAV = new Uint8Array(NX * NY); for (let y = 0; y < NY; y++) for (let x = 0; x < NX; x++) NAV[y * NX + x] = sdAt((x + .5) * NC, (y + .5) * NC) < -36 ? 1 : 0; for (let x = 0; x < NX; x++) NAV[x] = NAV[(NY - 1) * NX + x] = 0; for (let y = 0; y < NY; y++) NAV[y * NX + NX - 1] = 0;
  // só vale o mar ligado ao resto: lagos fechados ficam de fora
  const L = new Int32Array(NX * NY), cnt = [0]; let id = 0; for (let k = 0; k < NX * NY; k++) { if (!NAV[k] || L[k]) continue; id++; let n = 0; const st = [k]; L[k] = id; while (st.length) { const q = st.pop(); n++; for (const d of [1, -1, NX, -NX]) { const j = q + d; if (NAV[j] && !L[j]) { L[j] = id; st.push(j); } } } cnt.push(n); } const best = cnt.indexOf(Math.max(...cnt)); for (let k = 0; k < NX * NY; k++) if (L[k] !== best) NAV[k] = 0; }
function nearNav(x, y) { let b = -1, bd = 1e9; const cx = clamp(x / NC | 0, 0, NX - 1), cy = clamp(y / NC | 0, 0, NY - 1); for (let R = 0; R < 14 && b < 0; R++) for (let j = -R; j <= R; j++) for (let i = -R; i <= R; i++) { const X = cx + i, Y = cy + j; if (X < 0 || Y < 0 || X >= NX || Y >= NY || !NAV[Y * NX + X]) continue; const d = hyp((X + .5) * NC - x, (Y + .5) * NC - y); if (d < bd) { bd = d; b = Y * NX + X; } } if (b < 0) for (let k = 0; k < NX * NY; k++) if (NAV[k]) { const d = hyp((k % NX + .5) * NC - x, ((k / NX | 0) + .5) * NC - y); if (d < bd) { bd = d; b = k; } } return b; }
function clearSea(x1, y1, x2, y2) { const d = hyp(x2 - x1, y2 - y1), n = Math.ceil(d / 30); for (let i = 1; i < n; i++) if (sdAt(lerp(x1, x2, i / n), lerp(y1, y2, i / n)) > -34) return false; return true; }
function route(x1, y1, x2, y2) {
  if (clearSea(x1, y1, x2, y2)) return [[x2, y2]];
  const s = nearNav(x1, y1), g = nearNav(x2, y2); if (s < 0 || g < 0) return null;
  const G = new Float64Array(NX * NY).fill(1e9), P = new Int32Array(NX * NY).fill(-1), hp = [], gx = g % NX, gy = g / NX | 0;
  const push = (k, f) => { hp.push([f, k]); let i = hp.length - 1; while (i) { const p = i - 1 >> 1; if (hp[p][0] <= hp[i][0]) break; [hp[p], hp[i]] = [hp[i], hp[p]]; i = p; } };
  const pop = () => { const t = hp[0], l = hp.pop(); if (hp.length) { hp[0] = l; let i = 0; for (; ;) { let c = 2 * i + 1; if (c >= hp.length) break; if (c + 1 < hp.length && hp[c + 1][0] < hp[c][0]) c++; if (hp[i][0] <= hp[c][0]) break;[hp[c], hp[i]] = [hp[i], hp[c]]; i = c; } } return t[1]; };
  G[s] = 0; push(s, 0); let it = 0;
  while (hp.length && it++ < 120000) { const k = pop(); if (k === g) break; const x = k % NX, y = k / NX | 0; for (let j = -1; j < 2; j++) for (let i = -1; i < 2; i++) { if (!i && !j) continue; const X = x + i, Y = y + j; if (X < 0 || Y < 0 || X >= NX || Y >= NY) continue; const q = Y * NX + X; if (!NAV[q]) continue; if (i && j && (!NAV[y * NX + X] || !NAV[Y * NX + x])) continue; const c = G[k] + (i && j ? 1.414 : 1); if (c < G[q]) { G[q] = c; P[q] = k; push(q, c + hyp(X - gx, Y - gy)); } } }
  if (P[g] < 0 && g !== s) return null;
  const path = []; for (let k = g; k >= 0; k = P[k]) path.push([(k % NX + .5) * NC, ((k / NX | 0) + .5) * NC]); path.reverse();
  if (clearSea(path[path.length - 1][0], path[path.length - 1][1], x2, y2)) path.push([x2, y2]);
  const out = []; let cx = x1, cy = y1, i = 0; while (i < path.length) { let j = path.length - 1; while (j > i && !clearSea(cx, cy, path[j][0], path[j][1])) j--; out.push(path[j]);[cx, cy] = path[j]; i = j + 1; }
  return out;
}

/* ===== TESOUROS: locais escolhidos por terem referências visíveis ===== */
const CW = 860, CH = 600; // tamanho do recorte do pergaminho
function makePatch(cx, cy) { // pedaço do terreno para desenhar o mapa de um tesouro em outra região
  const x0 = Math.max(0, Math.floor((cx - CW / 2) / UX) - 4), y0 = Math.max(0, Math.floor((cy - CH / 2) / UY) - 4), w = Math.min(TW - x0, Math.ceil(CW / UX) + 9), h = Math.min(TH - y0, Math.ceil(CH / UY) + 9), g = A => { const o = new Float32Array(w * h); for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) o[j * w + i] = A[(y0 + j) * TW + x0 + i]; return o; };
  return { x0, y0, w, h, sd: g(SD), el: g(EL), vg: g(VEG), marks: MARKS.filter(m => Math.abs(m.x - cx) < CW / 2 + 40 && Math.abs(m.y - cy) < CH / 2 + 40) };
}
function patchSrc(p) { const f = A => (x, y) => { const u = clamp(x / UX - .5 - p.x0, 0, p.w - 1.001), v = clamp(y / UY - .5 - p.y0, 0, p.h - 1.001), i = u | 0, j = v | 0, a = u - i, b = v - j, o = j * p.w + i; return (A[o] * (1 - a) + A[o + 1] * a) * (1 - b) + (A[o + p.w] * (1 - a) + A[o + p.w + 1] * a) * b; }; return { sd: f(p.sd), el: f(p.el), vg: f(p.vg), marks: p.marks }; }
function makeSpot(avoid, near) {
  for (let t = 0; t < 6000; t++) {
    const m = pick(MARKS), a = rnd(TAU), d = rnd(90, 260), x = m.x + Math.cos(a) * d, y = m.y + Math.sin(a) * d;
    if (x < 300 || y < 300 || x > W - 300 || y > H - 300) continue;
    if (near && hyp(x - near[0], y - near[1]) > near[2]) continue;
    if (sdAt(x, y) < 22 || elAt(x, y) > .4 || vegAt(x, y) > .75) continue;
    if (avoid.some(q => hyp(q.x - x, q.y - y) < 500) || CITY.some(c => hyp(c.x - x, c.y - y) < 190) || hyp(m.x - x, m.y - y) < 70) continue;
    const cx = clamp(x + rnd(-190, 190), CW / 2, W - CW / 2), cy = clamp(y + rnd(-110, 110), CH / 2, H - CH / 2);
    const inn = q => Math.abs(q.x - cx) < CW / 2 - 50 && Math.abs(q.y - cy) < CH / 2 - 50;
    if (!inn(m)) continue;
    let sea = 0; for (let j = 0; j < 8; j++) for (let i = 0; i < 12; i++) if (sdAt(cx - CW / 2 + (i + .5) * CW / 12, cy - CH / 2 + (j + .5) * CH / 8) < 0) sea++;
    // regra das 3 referências: marcos + costa com desenho próprio
    const refs = MARKS.filter(inn).length + (sea > 14 && sea < 80 ? 2 : 0); if (refs < 3) continue;
    // precisa ser alcançável a pé a partir de uma praia
    let ok = false; for (let i = 0; i < 24 && !ok; i++) { const b = i / 24 * TAU; let clear = true; for (let r = 20; r < 900; r += 20) { const X = x + Math.cos(b) * r, Y = y + Math.sin(b) * r, s = sdAt(X, Y); if (elAt(X, Y) > .7) { clear = false; break; } if (s < -50) { ok = NAV[clamp(Y / NC | 0, 0, NY - 1) * NX + clamp(X / NC | 0, 0, NX - 1)] === 1; break; } } }
    if (ok) return { x, y, cx, cy };
  }
  return null;
}
'use strict';
/* ===== REGIÕES: 12 mares, cada um com relevo, cores e marcos próprios ===== */
const GRID = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]; // como as regiões se encaixam no mundo
const rpos = r => [r % 4, r / 4 | 0];
function seedR(s) { return () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const arc = (x, y, R, a0, a1, n, r, w = .5, sq = 1) => Array.from({ length: n }, (_, i) => { const a = a0 + (a1 - a0) * i / n, b = a0 + (a1 - a0) * (i + 1) / n; return [x + R * Math.cos(a), y + R * sq * Math.sin(a), x + R * Math.cos(b), y + R * sq * Math.sin(b), r, w]; });
const isl = (x, y, r, w = 1) => [x, y, x, y, r, w];
const path = (p, r) => p.slice(1).map((q, i) => [p[i][0], p[i][1], q[0], q[1], Array.isArray(r) ? r[i] : r]);
function sprinkle(land, seed, n, r0, r1, gap, x0 = 250, x1 = 9350, y0 = 250, y1 = 6150) { const r = seedR(seed); let t = 0, k = 0; while (k < n && t++ < 6000) { const x = x0 + r() * (x1 - x0), y = y0 + r() * (y1 - y0), R = r0 + r() * (r1 - r0); if (land.some(l => { const L = Math.hypot(l[2] - l[0], l[3] - l[1]), m = Math.max(1, Math.ceil(L / 200)); for (let i = 0; i <= m; i++) if (Math.hypot(x - l[0] - (l[2] - l[0]) * i / m, y - l[1] - (l[3] - l[1]) * i / m) < l[4] + R + gap) return true; return false; })) continue; const d = r() * 6.28, q = r() * R * 1.4; land.push([x, y, x + Math.cos(d) * q, y + Math.sin(d) * q, R, .5]); k++; } }
/* Terras: cápsulas [x1,y1,x2,y2,raio,deformação] */
const L0 = [
  [-300, 0, -250, 6400, 1330, 1], [600, 650, 1500, 880, 400, 1], [800, 2050, 2450, 1760, 210, 1], [2450, 1760, 2720, 2010, 95, .7],
  [700, 4700, 1700, 4850, 600, 1], [2650, 720, 2850, 760, 270, 1], [2330, 3680, 2420, 3760, 260, 1],
  [4300, 1350, 4300, 1350, 610, 1], [4780, 1080, 4850, 1050, 360, 1], [3880, 1720, 3850, 1760, 310, 1],
  [4700, 3480, 4700, 3480, 680, 1], [5480, 3280, 5600, 3300, 570, 1], [5150, 3900, 5180, 3950, 470, 1],
  [3050, 2740, 3050, 2740, 58, .2], [3215, 2850, 3215, 2850, 72, .2], [3130, 3015, 3130, 3015, 54, .2],
  [8050, 2420, 8050, 2420, 430, 1], [8420, 3270, 8420, 3270, 460, 1],
  [3000, 5620, 4720, 5360, 320, 1], [8700, 5320, 8700, 5320, 500, 1], [8330, 5680, 8330, 5680, 310, 1],
  [6330, 2560, 6360, 2620, 240, 1], [7320, 3900, 7340, 3920, 235, 1], [1900, 6000, 2050, 6060, 200, 1], [5650, 5900, 5750, 5920, 170, 1],
  [7170, 1180, 7200, 330, 150, .5]
];
// Gancho: arco
for (let i = 0; i < 9; i++) { const a = i / 9 * 3.5, b = (i + 1) / 9 * 3.5; L0.push([6640 + 530 * Math.cos(a), 1230 + 530 * Math.sin(a), 6640 + 530 * Math.cos(b), 1230 + 530 * Math.sin(b), 145 - i * 7, .45]); }
// Atol: anel de ilhotas
for (let i = 0; i < 9; i++) { const a = i / 9 * 6.283185307 + .2, r = 640, w = .1 + (i % 3) * .06; L0.push([6900 + r * Math.cos(a - w), 5000 + r * .82 * Math.sin(a - w), 6900 + r * Math.cos(a + w), 5000 + r * .82 * Math.sin(a + w), 58 + (i * 37 % 5) * 13, .5]); }
{ const r = seedR(77); let n = 0; while (n < 26) { const x = 1900 + r() * 7300, y = 250 + r() * 5900; if (L0.some(l => Math.hypot(x - (l[0] + l[2]) / 2, y - (l[1] + l[3]) / 2) < l[4] + 330)) continue; const d = r() * 6.283185307, q = 30 + r() * 80; L0.push([x, y, x + Math.cos(d) * q, y + Math.sin(d) * q, 32 + r() * 62, .5]); n++; } }

/* Águas escavadas: rios, lagos, canais, enseadas */
const C0 = [
  [700, 4150, 1100, 4450, 15], [1100, 4450, 1560, 4720, 17], [1560, 4720, 2000, 4700, 18], [2000, 4700, 2600, 4640, 24], [1560, 4720, 1900, 5080, 16], [1900, 5080, 2200, 5600, 24],
  [850, 1400, 1080, 1700, 15], [1080, 1700, 1020, 2350, 16], [1020, 2350, 1500, 2700, 24],
  [3840, 4950, 3960, 6100, 78], [5300, 4700, 5230, 3980, 62], [4300, 1330, 4300, 1330, 74], [4470, 5420, 4500, 5420, 78],
  [5050, 3150, 5100, 2820, 15], [5100, 2820, 5010, 2500, 20], [8330, 5180, 8250, 5080, 190], [500, 2950, 1300, 2980, 190], [8420, 3230, 8420, 3230, 62], [8420, 3230, 8800, 3420, 14], [8800, 3420, 9100, 3480, 20]
];
/* Montanhas [x1,y1,x2,y2,raio,altura] */
const M0 = [
  [620, 420, 1000, 1000, 380, .95], [250, 3350, 650, 3950, 380, .8], [4300, 1330, 4300, 1330, 460, 1.05], [4750, 3180, 5650, 3120, 330, 1], [8750, 5330, 8760, 5340, 330, .95],
  [8050, 2330, 8080, 2350, 200, .6], [3050, 2740, 3050, 2740, 60, .9], [3215, 2850, 3215, 2850, 74, 1], [3130, 3015, 3130, 3015, 56, .85], [7190, 500, 7190, 420, 130, .55], [3250, 5560, 3500, 5520, 190, .6], [2560, 1760, 2700, 1960, 90, .5]
];
const V0 = [[4300, 1350, 1100], [8650, 5400, 900]];
const RF0 = [[6900, 5000, 900], [3130, 2870, 420], [6640, 1230, 480], [2420, 3720, 600], [6340, 2590, 520]];

const SUB0 = [['Costa da Garra', 900, 1700], ['Foz Verde', 1200, 4900], ['Baía Funda', 1700, 2900], ['Ilha do Vulcão', 4300, 1350], ['Os Três Dentes', 3130, 2870], ['Grande Dente', 5100, 3500], ['Ilha do Gancho', 6750, 1200], ['As Gêmeas', 8230, 2850], ['Colar de Pérolas', 6900, 5000], ['Ilha Comprida', 3850, 5500], ['Terra Negra', 8600, 5450], ['Ilha das Palmas', 2750, 740], ['Ilha da Baleia', 2370, 3720]];
const MK0 = [
  ['arco', 2690, 1960], ['dente', 3050, 2740], ['dente', 3215, 2850], ['dente', 3130, 3015], ['baleia', 2300, 3850], ['baleia', 6450, 1760], ['circulo', 4960, 3700], ['circulo', 1500, 1000],
  ['piramide', 1300, 4880], ['arvore', 8230, 3420], ['arvore', 3450, 5700], ['naufragio', 6900, 5560], ['naufragio', 7820, 2130], ['farol', 7190, 270], ['farol', 5900, 3700], ['caveira', 8470, 5600], ['caveira', 1650, 650],
  ['obelisco', 4900, 1000], ['obelisco', 4420, 5250], ['fonte', 4000, 1700], ['palmas', 6330, 4720], ['palmas', 2650, 640], ['cruzes', 5480, 3620], ['cruzes', 1250, 2100], ['piramide', 7980, 2560], ['circulo', 8650, 5700], ['fonte', 850, 5300],
  ['arvore', 700, 1800], ['obelisco', 1850, 4550], ['palmas', 7400, 3850], ['caveira', 6390, 2640], ['baleia', 3180, 5880], ['arco', 6130, 1330], ['naufragio', 1980, 5950], ['cruzes', 4620, 3330], ['farol', 5680, 5880], ['obelisco', 2480, 3560]
];
const CT0 = [
  ['Porto Álvoro', 'ENG', 2, 60, 'food', 'spice', 1350, 2380], ['Baía da Coroa', 'ENG', 4, 210, 'food', 'spice', 1900, 900], ['Cabo dos Ventos', 'ENG', 1, 34, 'sugar', 'food', 3950, 1950],
  ['Porto Real de Oro', 'ESP', 4, 240, 'sugar', 'spice', 5900, 3050], ['Santa Cruz del Mar', 'ESP', 3, 150, 'food', 'sugar', 4150, 3650], ['Villa Esperanza', 'ESP', 1, 38, 'spice', 'food', 2300, 4950],
  ['Nova Amsterdã', 'HOL', 4, 200, 'spice', 'sugar', 8450, 2350], ['Porto Dique', 'HOL', 2, 72, 'spice', 'food', 7050, 850], ['Baía Tulipa', 'HOL', 2, 64, 'sugar', 'spice', 7500, 4050],
  ['Saint-Clair', 'FRA', 3, 160, 'sugar', 'food', 3500, 5900], ['Belle-Rive', 'FRA', 2, 78, 'spice', 'sugar', 4900, 1450], ['Petit-Roc', 'FRA', 1, 32, 'food', 'sugar', 8250, 5950],
  ['Toca do Corvo', 'PIR', 2, 90, 'food', 'sugar', 7480, 5250]
];

/* cores: grama clara/escura/tufos, areia, rocha escura/clara, copa escura/clara, água rasa→funda */
const PAL = (g0, g1, g2, sand, r0, r1, t0, t1, c0, c1, c2, c3) => [g0, g1, g2, sand, r0, r1, t0, t1, c0, c1, c2, c3];
const P0 = PAL('#73c24d', '#c2db61', '#4da352', '#ffebb5', '#a88f7d', '#dbc4a6', '#1f5e36', '#8bbd4a', '#9eedd4', '#29c2c2', '#097899', '#05456e');
const RG = [
  { n: 'Costa dos Dentes', d: 'Falésias verdes e pedras pontudas no mar', tier: 0, LAND: L0, CUT: C0, MTN: M0, VOLC: V0, REEF: RF0, SUB: SUB0, MK: MK0, CT: CT0, moon: [4640, 3820, 185, 4720, 3770, 135], pal: P0, tree: 1, aut: .93 },
  { n: 'Mar das Brumas', d: 'Fiordes, pinheiros e neve sob a neblina', tier: 1, pal: PAL('#5f8f6a', '#93a878', '#3f7159', '#cfc6ae', '#5f6470', '#a3a9b0', '#123a35', '#4d7f5c', '#a9d3cc', '#4f9aa3', '#255f78', '#143a55'), tree: 1.25, aut: 2, snow: .5, fog: .55, fogc: '#c3d3dc' },
  { n: 'Serra Quebrada', d: 'Cânions vermelhos, mesas e canais estreitos', tier: 3, pal: PAL('#b9a24e', '#dcb866', '#8f8a42', '#f3c98c', '#8c3f27', '#d98a55', '#3c5a2c', '#9aa04a', '#b6ecd2', '#35b5b0', '#0f7391', '#0a4568'), tree: .5, aut: .8, rock: 1 },
  { n: 'Terras de Cinza', d: 'Vulcões, areia preta e rios de lava', tier: 6, pal: PAL('#5c6a4a', '#8a8a55', '#3f5242', '#4a434a', '#2c2529', '#6b565a', '#1b3a2c', '#5d7a3e', '#8fd0c4', '#2a8f98', '#125a75', '#0a3450'), tree: .7, aut: .7, lava: 1, ash: 1 },
  { n: 'Delta Verde', d: 'Mangue, canais e ilhas de lama', tier: 1, pal: PAL('#5fae45', '#9ccb4c', '#3a8a45', '#c9ad78', '#7d6b52', '#a8977a', '#0f4a2c', '#63a83a', '#b9d9a0', '#5fae8e', '#2a7f7e', '#175666'), tree: 1.5, aut: 2 },
  { n: 'Mil Ilhotas', d: 'Atóis, coqueiros e mar de cristal', tier: 2, pal: PAL('#8fd35a', '#d3ea72', '#5dbb58', '#fff6d6', '#c9b79a', '#efe2c4', '#2a7a3c', '#b5db55', '#cffbe8', '#4be0d6', '#12a0c0', '#0a5f92'), tree: .9, aut: 2, clear: 1 },
  { n: 'Selva Funda', d: 'Mata fechada, lagos e ruínas perdidas', tier: 4, pal: PAL('#3f9a45', '#7cc24e', '#27733e', '#e3cb94', '#6d6a5c', '#a5a08a', '#0a3d2a', '#3f9c44', '#a4e8c8', '#2db39e', '#0f7282', '#0a4560'), tree: 1.9, aut: .97 },
  { n: 'Costa Branca', d: 'Dunas, salinas e um deserto à beira-mar', tier: 5, pal: PAL('#d9cf8e', '#f0e3ae', '#b7b96a', '#ffefc8', '#c4a98c', '#f0ddc2', '#4a7a3a', '#a9c35a', '#d8fff2', '#62e3da', '#1c9bbb', '#0d5a8a'), tree: .28, aut: 2, dune: 1 },
  { n: 'Mar de Vidro', d: 'Geleiras azuis, icebergs e silêncio', tier: 5, south: 1, pal: PAL('#dfeaf0', '#f4fafc', '#b9cfda', '#e6eef2', '#7f97a8', '#c9dce6', '#1f4a50', '#6f9a98', '#cdf3f6', '#7fd0e0', '#2f86ac', '#123f66'), tree: .35, aut: 2, snow: .55, fog: .25, fogc: '#dcecf4' },
  { n: 'Mar dos Afogados', d: 'Cascos partidos, recifes e névoa verde', tier: 6, south: 1, pal: PAL('#55684c', '#7f8a58', '#3a4f42', '#b3a884', '#4a4a48', '#857f70', '#16332a', '#4f6a42', '#9fc7a8', '#3f8a7c', '#1c5a60', '#0b2c3a'), tree: .7, aut: .9, fog: .6, fogc: '#9fb8a4' },
  { n: 'Terra dos Gigantes', d: 'Rochedos enormes, flores rosadas e cachoeiras', tier: 7, south: 1, pal: PAL('#6fb85a', '#b8d86a', '#3f8f56', '#ffe0c0', '#8a6a78', '#d8b0a8', '#8a2f5a', '#f08ab0', '#b8f0dc', '#3fc4b8', '#14809a', '#0b4870'), tree: 1.5, aut: 2, rock: 1 },
  { n: 'Fim do Mundo', d: 'Cristais, areia violeta e um céu que não se apaga', tier: 8, south: 1, pal: PAL('#5a4a78', '#8a6aa0', '#3f3560', '#c9a8d0', '#2c2340', '#6f5a8a', '#1c2f4a', '#4a8a9a', '#b0d8f0', '#5a8ad0', '#2f4a9a', '#141f56'), tree: .6, aut: 2, lava: 1 }
];
/* --- geografia das 7 regiões novas --- */
{ // 1 Brumas: costa norte recortada por fiordes
  const L = [[-400, -260, 10000, -260, 1330, 1.2], [1900, 2900, 3150, 3500, 240, 1], [4900, 2600, 5800, 3350, 320, 1], [7650, 3150, 8500, 2650, 270, 1], [3700, 5250, 4550, 4980, 520, 1], [1100, 4600, 1500, 5300, 260, 1], ...arc(7250, 5050, 560, .9, 5.6, 8, 125, .5)]; sprinkle(L, 11, 30, 34, 105, 210, 300, 9300, 1700, 6150);
  Object.assign(RG[1], { LAND: L, CUT: [...path([[1450, 1500], [1500, 800], [1250, 250]], [105, 60]), ...path([[2950, 1500], [2850, 900], [3150, 380]], [100, 62]), ...path([[4400, 1500], [4500, 700], [4250, 200]], [115, 66]), ...path([[6150, 1500], [6050, 850], [6400, 350]], [100, 60]), ...path([[7800, 1500], [7900, 800], [7650, 300]], [110, 64]), ...path([[4000, 4850], [4250, 5250], [4050, 5600]], [22, 26]), [5350, 2950, 5400, 3000, 95]], MTN: [[300, 100, 1000, 500, 420, 1], [1900, 200, 2500, 700, 430, 1.05], [3500, 150, 4000, 750, 400, 1.1], [5000, 200, 5700, 700, 450, 1.05], [6800, 200, 7300, 800, 400, 1.1], [8300, 150, 9200, 700, 450, 1], [3800, 5200, 4400, 5050, 300, .9], [5000, 2750, 5600, 3200, 230, .85], [2200, 3050, 2900, 3400, 170, .7], [8000, 2950, 8300, 2780, 180, .75], [7750, 4700, 7760, 4710, 110, .6]], VOLC: [], REEF: [[7250, 5050, 620]], SUB: [['Fiorde do Machado', 1400, 700], ['Costa Gelada', 2500, 600], ['Fiorde da Agulha', 4400, 700], ['Muralha Branca', 5900, 600], ['Fiorde do Uivo', 7800, 700], ['Ilha Comprida do Norte', 2500, 3200], ['Ilha do Espelho', 5350, 3000], ['Ilha da Navalha', 8100, 2900], ['Ilha do Lobo', 4100, 5100], ['Ferradura', 7250, 5050], ['Ilha do Eremita', 1300, 4950]], mt: ['cabeca', 'circulo', 'naufragio', 'obelisco', 'cristal', 'farol', 'cruzes', 'moinho', 'baleia', 'caveira'] });
}
{ // 2 Serra Quebrada: continente partido por um cânion navegável
  const L = [isl(4700, 3200, 1450), isl(3150, 2700, 850), isl(6500, 3750, 1000), isl(4700, 1650, 620), isl(5600, 4900, 620), [900, 5100, 1500, 5500, 340, 1], [7900, 900, 8500, 1250, 420, 1], [1100, 900, 1500, 1300, 330, 1], isl(8650, 5400, 380)]; sprinkle(L, 23, 24, 34, 110, 230);
  Object.assign(RG[2], { LAND: L, CUT: [...path([[2350, 900], [3500, 1900], [4250, 2650], [4900, 3700], [5250, 4500], [5050, 5900]], [130, 110, 100, 105, 130]), ...path([[7900, 2700], [6700, 2950], [5650, 2900], [4600, 3250]], [120, 95, 80]), ...path([[1900, 3700], [3000, 3500], [3700, 3650]], [80, 40]), [6700, 4200, 6750, 4230, 130], [8150, 1080, 8200, 1090, 90]], MTN: [[3000, 2200, 3700, 2900, 380, .95], [3900, 3300, 4400, 3900, 330, 1], [5000, 2100, 5700, 2500, 380, 1.05], [5700, 3400, 6400, 3500, 330, .95], [5600, 4500, 6200, 4900, 330, .9], [4500, 1450, 5000, 1600, 280, .85], [6900, 3500, 7200, 3900, 260, .8], [8000, 850, 8450, 1000, 220, .8], [1100, 5150, 1450, 5400, 210, .75], [1250, 1050, 1350, 1150, 200, .7], [8650, 5400, 8660, 5410, 230, .85]], VOLC: [], REEF: [], SUB: [['Garganta Vermelha', 3400, 1800], ['Mesa do Rei', 4200, 3600], ['Passo da Águia', 5300, 2300], ['Estreito do Eco', 6700, 2950], ['Planalto do Sol', 6500, 3900], ['Dedos de Pedra', 5700, 4900], ['Ilha do Lagarto', 1250, 5300], ['Ilha do Poço', 8200, 1080], ['Rochedo Solto', 1300, 1100], ['Pedra do Trovão', 8650, 5400], ['Costa Rubra', 2700, 2900]], mt: ['cabeca', 'arco', 'piramide', 'caveira', 'poco', 'circulo', 'obelisco', 'cristal', 'cruzes', 'fonte'] });
}
{ // 3 Terras de Cinza: arco de vulcões
  const V = [[1300, 1500, 560], [2900, 3100, 480], [4500, 4350, 640], [6500, 4700, 520], [8250, 3700, 600], [7300, 1500, 500], [4700, 1500, 420], [1500, 5000, 430]], L = []; for (const v of V) { L.push(isl(v[0], v[1], v[2])); L.push([v[0] + v[2] * .5, v[1] + v[2] * .5, v[0] + v[2] * .9, v[1] + v[2] * .35, v[2] * .42, 1]); L.push([v[0] - v[2] * .6, v[1] - v[2] * .2, v[0] - v[2] * .9, v[1] + v[2] * .4, v[2] * .36, 1]); } sprinkle(L, 37, 34, 34, 120, 200);
  Object.assign(RG[3], { LAND: L, CUT: [...V.filter((_, i) => i % 2 === 0).map(v => [v[0], v[1], v[0], v[1], v[2] * .13]), [8900, 4300, 8300, 4050, 95], [4100, 4950, 4500, 4700, 90]], MTN: V.map(v => [v[0], v[1], v[0] + 1, v[1], v[2] * .78, 1.08]), VOLC: V.map(v => [v[0], v[1], v[2] * 2]), REEF: [], SUB: [['Monte Ira', 1300, 1500], ['Fornalha', 2900, 3100], ['Boca do Dragão', 4500, 4350], ['Cinzeiro', 6500, 4700], ['Trono Negro', 8250, 3700], ['Chaminé', 7300, 1500], ['Vulcão Mudo', 4700, 1500], ['Brasa Velha', 1500, 5000]], mt: ['caveira', 'fonte', 'cristal', 'obelisco', 'cruzes', 'naufragio', 'cabeca', 'piramide', 'arco'] });
}
{ // 4 Delta Verde: um leque de canais
  const L = [[-200, -200, -200, 6600, 3900, 1.3], [3300, 1500, 3800, 1900, 500, 1], [3400, 4500, 4100, 4300, 560, 1], [4300, 3000, 4700, 3100, 330, 1]]; sprinkle(L, 41, 46, 45, 190, 120, 4300, 9300, 250, 6150);
  const F = []; const ends = [[4300, 350], [4900, 1550], [5300, 2500], [5400, 3550], [5000, 4700], [4300, 5950]]; ends.forEach((e, i) => { const m = [1900 + (i % 2) * 260, 900 + i * 900]; F.push(...path([[650, 3150 + (i - 2.5) * 90], [1200, 2200 + i * 400], m, [3100, (m[1] + e[1]) / 2 + (i % 2 ? 90 : -90)], e], [48, 72, 90, 110])); });
  Object.assign(RG[4], { LAND: L, CUT: [...F, ...path([[1900, 900], [2160, 1800], [1900, 2700], [2160, 3600], [1900, 4500], [2160, 5400]], 74), ...path([[3100, 700], [3150, 1700], [3250, 2700], [3300, 3700], [3200, 4800], [3050, 5700]], 82), [1000, 5200, 1100, 5250, 130], [900, 900, 960, 930, 110]], MTN: [[200, 1700, 500, 2200, 240, .55], [250, 4400, 500, 4800, 230, .5]], VOLC: [], REEF: [[6500, 2000, 900], [7000, 4500, 1000]], SUB: [['Nascente', 700, 3200], ['Braço do Norte', 2600, 900], ['Braço da Garça', 3400, 1900], ['Ilhas de Lama', 4500, 2700], ['Braço do Jacaré', 3500, 3700], ['Braço do Sul', 3200, 5200], ['Mangue Alto', 1000, 1400], ['Charco dos Sinos', 1000, 5000], ['Cacos Verdes', 7000, 1700], ['Cacos do Sul', 7000, 4600]], mt: ['arvore', 'lotus', 'cabeca', 'naufragio', 'cruzes', 'palmas', 'moinho', 'circulo', 'baleia'] });
}
{ // 5 Mil Ilhotas: atóis e ilhotas
  const L = []; const A = [[1700, 1500, 620, 8], [4500, 1300, 480, 7], [7700, 1700, 760, 10], [2600, 4400, 780, 10], [5700, 3900, 560, 8], [8200, 4900, 520, 7]]; A.forEach(([x, y, R, n], k) => { for (let i = 0; i < n; i++) { const a = i / n * 6.283 + k, w = .12 + (i * 3 + k) % 4 * .055; L.push([x + R * Math.cos(a - w), y + R * .84 * Math.sin(a - w), x + R * Math.cos(a + w), y + R * .84 * Math.sin(a + w), 60 + (i * 37 + k * 11) % 5 * 14, .5]); } }); L.push([4700, 5450, 5100, 5550, 270, 1], isl(2600, 4400, 150, .6), isl(7700, 1700, 170, .7)); sprinkle(L, 59, 62, 34, 105, 90);
  Object.assign(RG[5], { LAND: L, CUT: [], MTN: [[4900, 5480, 4950, 5500, 140, .55], [7700, 1700, 7701, 1700, 90, .55]], VOLC: [], REEF: [...A.map(a => [a[0], a[1], a[2] * 1.5]), [5000, 5500, 700], [6500, 5700, 700], [3300, 2700, 800]], SUB: [['Atol da Lua', 1700, 1500], ['Atol do Anel', 4500, 1300], ['Grande Atol', 7700, 1700], ['Atol das Tartarugas', 2600, 4400], ['Atol Partido', 5700, 3900], ['Atol do Fim', 8200, 4900], ['Ilha do Meio', 4900, 5500], ['Baixios Azuis', 3300, 2700], ['Migalhas', 6500, 5700]], mt: ['palmas', 'naufragio', 'baleia', 'cabeca', 'farol', 'lotus', 'circulo', 'arco', 'cristal', 'palmas'] });
}
{ // 6 Selva Funda: duas massas e um mar interior
  const L = [[2100, 1900, 2300, 4500, 1350, 1.2], [7300, 1700, 7500, 4300, 1250, 1.2], [3500, 5400, 6100, 5700, 420, 1], [4300, 700, 5200, 600, 330, 1], isl(4850, 3100, 330)]; sprinkle(L, 67, 22, 34, 110, 170);
  Object.assign(RG[6], { LAND: L, CUT: [...path([[900, 2300], [1900, 2500], [2700, 2900], [3700, 2800]], [16, 20, 34]), ...path([[1500, 4900], [2100, 4300], [2900, 4300], [3800, 4200]], [16, 20, 34]), ...path([[8300, 2100], [7500, 2500], [6700, 2600], [5900, 2700]], [16, 20, 34]), ...path([[8200, 4500], [7400, 4100], [6400, 4300], [6000, 4600]], [18, 22, 40]), [4800, 4900, 4900, 6200, 90], [2050, 3300, 2350, 3500, 170], [7350, 3300, 7500, 3250, 150], [1700, 1500, 1750, 1520, 120], [4850, 3100, 4860, 3100, 85]], MTN: [[1300, 2900, 1700, 3700, 260, .75], [7900, 2900, 8200, 3600, 260, .8], [2600, 1500, 2900, 1800, 220, .6], [6900, 1500, 7100, 1700, 210, .6], [4500, 5550, 4550, 5560, 170, .5]], VOLC: [], REEF: [], SUB: [['Mata do Jaguar', 2100, 1700], ['Lago Escondido', 2200, 3400], ['Mata das Vozes', 2200, 4700], ['Mar de Dentro', 4850, 3100], ['Mata do Oriente', 7300, 1700], ['Lago dos Reis', 7400, 3280], ['Raízes Fundas', 7500, 4500], ['Istmo das Ruínas', 4700, 5550], ['Ilha das Orquídeas', 4750, 650]], mt: ['piramide', 'cabeca', 'lotus', 'arvore', 'circulo', 'piramide', 'obelisco', 'fonte', 'caveira', 'cruzes'] });
}
{ // 7 Costa Branca: deserto ao sul, restingas compridas ao norte
  const L = [[-400, 6700, 10000, 6700, 1950, 1.3], [1500, 3300, 3400, 3000, 120, .7], [4000, 2700, 6100, 2900, 135, .7], [6800, 3100, 8600, 2700, 125, .7], [2100, 1300, 2700, 1600, 330, 1], [6600, 1000, 7300, 1300, 360, 1], isl(4600, 1100, 270)]; sprinkle(L, 83, 18, 34, 100, 210, 300, 9300, 250, 4000);
  Object.assign(RG[7], { LAND: L, CUT: [[2500, 4900, 2600, 4950, 420], [2500, 4500, 2450, 4900, 160], [6900, 5100, 7300, 5150, 330], [6700, 4500, 6900, 4900, 130], ...path([[4700, 6300], [4600, 5700], [4900, 5200], [4700, 4500]], [22, 28, 42]), [600, 5500, 700, 5520, 120], [8800, 5600, 8900, 5620, 130]], MTN: [[3700, 5700, 4000, 6000, 230, .6], [5600, 5700, 6000, 6000, 240, .65], [8300, 6000, 8600, 6100, 210, .55], [2300, 1400, 2500, 1500, 170, .6], [6850, 1100, 7050, 1200, 190, .65]], VOLC: [], REEF: [[2900, 3500, 800], [5000, 3200, 900], [7700, 3300, 800]], SUB: [['Baía de Sal', 2550, 4900], ['Restinga do Oeste', 2400, 3150], ['Restinga do Meio', 5000, 2800], ['Restinga do Leste', 7700, 2900], ['Lagoa Redonda', 7100, 5100], ['Dunas do Silêncio', 3800, 5800], ['Dunas Altas', 5800, 5800], ['Oásis Perdido', 700, 5500], ['Rochedo Claro', 2400, 1450], ['Ilha do Mármore', 6950, 1150]], mt: ['poco', 'obelisco', 'piramide', 'baleia', 'naufragio', 'cabeca', 'moinho', 'arco', 'farol', 'cristal'] });
}
{ // 8 Mar de Vidro: banquisa ao sul, línguas de gelo e icebergs
  const L = [[-400, 6750, 10000, 6750, 1500, 1.3], [1500, 5300, 1750, 4000, 300, 1], [4100, 5350, 4300, 4300, 330, 1], [6900, 5300, 6700, 3900, 310, 1], isl(2900, 1700, 620), isl(5600, 1500, 480), isl(8300, 2100, 640), isl(5300, 3000, 260)]; sprinkle(L, 91, 44, 32, 92, 170, 300, 9300, 300, 4600);
  Object.assign(RG[8], { LAND: L, CUT: [...path([[2900, 6000], [3000, 5500], [2850, 5000]], [70, 130]), ...path([[5500, 6100], [5600, 5600], [5450, 5100]], [64, 120]), ...path([[8200, 6000], [8300, 5500], [8150, 5000]], [70, 130]), [2900, 1700, 2950, 1720, 120], [8350, 2150, 8900, 2300, 46]], MTN: [[1500, 5000, 1700, 4300, 190, .9], [4150, 5100, 4280, 4500, 210, .95], [6850, 5100, 6720, 4200, 200, .9], [2600, 1400, 2800, 1300, 210, .85], [5600, 1480, 5650, 1500, 240, .9], [8100, 1900, 8300, 1700, 250, 1], [800, 6000, 2200, 6100, 260, .7], [6200, 6000, 7600, 6050, 260, .7]], VOLC: [], REEF: [], SUB: [['Dente de Gelo', 1600, 4600], ['Língua Branca', 4200, 4800], ['Agulha Fria', 6800, 4600], ['Ilha do Urso', 2900, 1700], ['Ilha do Sopro', 5600, 1500], ['Coroa de Gelo', 8300, 2100], ['Baía Muda', 2950, 5500], ['Baía do Eco', 5550, 5600], ['Pedra Azul', 5300, 3000], ['Mil Agulhas', 3700, 3200]], mt: ['cristal', 'baleia', 'dente', 'naufragio', 'circulo', 'farol', 'obelisco', 'cabeca', 'caveira', 'cruzes'] });
}
{ // 9 Mar dos Afogados: anéis de recife, ilhas estreitas e um redemoinho de terra no meio
  const L = [...arc(4800, 3100, 1500, .5, 5.3, 12, 210, .8, .8), ...arc(4800, 3100, 620, 2.4, 7.4, 8, 130, .6, .8), [900, 900, 2100, 1300, 300, 1], [7400, 900, 8700, 1300, 320, 1], [800, 5200, 2000, 5500, 330, 1], [7500, 5400, 8800, 5100, 320, 1], isl(1000, 3100, 380), isl(8600, 3200, 400)]; sprinkle(L, 97, 34, 32, 96, 190);
  Object.assign(RG[9], { LAND: L, CUT: [[1000, 3100, 1040, 3110, 90], [8600, 3200, 8640, 3210, 95], ...path([[7400, 1050], [8000, 1100], [8700, 900]], [18, 26])], MTN: [[1300, 1000, 1700, 1150, 190, .7], [7900, 1000, 8300, 1180, 200, .75], [1200, 5300, 1600, 5400, 200, .75], [8000, 5300, 8400, 5200, 200, .7], [3500, 2500, 3600, 3500, 130, .7], [5900, 3900, 6000, 4000, 130, .65]], VOLC: [], REEF: [[4800, 3100, 1700], [1800, 2200, 600], [7600, 4300, 700]], SUB: [['Espiral dos Mortos', 4800, 3100], ['Cemitério do Norte', 1500, 1100], ['Costelas', 3400, 3100], ['Cemitério do Leste', 8100, 1100], ['Cais Afundado', 1400, 5350], ['Mastros Tortos', 8200, 5250], ['Olho do Afogado', 1000, 3100], ['Âncora Perdida', 8600, 3200], ['Vala Comum', 4800, 5200]], mt: ['naufragio', 'naufragio', 'caveira', 'cruzes', 'baleia', 'farol', 'obelisco', 'naufragio', 'dente', 'cabeca'] });
}
{ // 10 Terra dos Gigantes: rochedos redondos com canais entre eles
  const G = [[1700, 1500, 720], [4100, 1300, 640], [6600, 1600, 760], [8600, 3000, 560], [2600, 3700, 800], [5200, 3900, 720], [7200, 4700, 680], [1100, 5300, 480], [4000, 5700, 470]], L = []; for (const v of G) { L.push(isl(v[0], v[1], v[2])); L.push([v[0] - v[2] * .5, v[1] + v[2] * .4, v[0] - v[2] * .85, v[1] + v[2] * .6, v[2] * .36, 1]); } sprinkle(L, 103, 30, 32, 100, 190);
  Object.assign(RG[10], { LAND: L, CUT: [...G.filter((_, i) => i % 2 === 0).map(v => [v[0], v[1], v[0] + 30, v[1], v[2] * .2]), ...path([[2600, 3700], [2900, 4200], [3300, 4700]], [18, 30]), ...path([[6600, 1600], [6900, 2100], [7300, 2500]], [18, 30]), ...path([[7200, 4700], [7000, 5200], [6700, 5600]], [18, 30])], MTN: G.map(v => [v[0] - v[2] * .15, v[1] - v[2] * .2, v[0] + v[2] * .3, v[1] - v[2] * .1, v[2] * .46, 1.05]), VOLC: [], REEF: [], SUB: [['Ombro do Gigante', 1700, 1500], ['Testa de Pedra', 4100, 1300], ['Trono das Flores', 6600, 1600], ['Punho', 8600, 3000], ['Coração de Pedra', 2600, 3700], ['Jardim Alto', 5200, 3900], ['Véu da Noiva', 7200, 4700], ['Calcanhar', 1100, 5300], ['Joelho', 4000, 5700]], mt: ['cabeca', 'cabeca', 'arvore', 'fonte', 'lotus', 'arco', 'circulo', 'piramide', 'obelisco', 'cristal'] });
}
{ // 11 Fim do Mundo: duas garras de cristal em volta de um mar escuro
  const L = [...arc(4900, 3200, 2500, 1.9, 4.5, 10, 380, 1, .86), ...arc(4900, 3200, 2500, 5.1, 7.5, 9, 380, 1, .86), isl(4900, 3200, 470), isl(700, 900, 360), isl(8900, 900, 340), isl(800, 5500, 360), isl(8900, 5500, 340)]; sprinkle(L, 109, 36, 32, 98, 200);
  Object.assign(RG[11], { LAND: L, CUT: [[4900, 3200, 4930, 3210, 110], ...path([[2200, 3200], [2700, 3100], [3200, 3200]], [20, 40]), ...path([[7500, 3300], [7000, 3200], [6600, 3250]], [20, 40])], MTN: [[2600, 2300, 2500, 3000, 210, 1], [2600, 4000, 2900, 4500, 200, .95], [7300, 2300, 7400, 3000, 210, 1], [7100, 4300, 6700, 4800, 200, .95], [4900, 3000, 5000, 3000, 190, .9], [700, 900, 720, 900, 180, .8], [8900, 5500, 8920, 5500, 180, .8]], VOLC: [[4900, 3200, 700], [2500, 2700, 600], [7350, 2700, 600]], REEF: [[4900, 1200, 600], [4900, 5300, 600]], SUB: [['Garra do Oeste', 2500, 3200], ['Garra do Leste', 7350, 3200], ['Olho do Mundo', 4900, 3200], ['Última Luz', 700, 900], ['Espinho', 8900, 900], ['Praia Violeta', 800, 5500], ['Sino de Cristal', 8900, 5500], ['Passagem Final', 4900, 1200], ['Mar Sem Nome', 4900, 5300]], mt: ['cristal', 'cristal', 'obelisco', 'caveira', 'circulo', 'arco', 'farol', 'cabeca', 'fonte', 'piramide'] });
}
/* --- cidades das regiões novas: [nação, nomes] --- */
const NAMES_C = {
  ENG: ['Porto Nelson', 'Forte Brigada', 'Enseada Rubra', 'Kingsmere', 'Blackwater', 'Porto Harrow', 'Stonehaven', 'Whitecliff', 'Raven Rock', 'Porto Wexley', 'Ashford', 'Gull Point', 'Dunmore', 'Forte Albion', 'Saltmarsh', 'Porto Kendal', 'Foxhaven', 'Marlow', 'Thornbay', 'Eastwick', 'Porto Drake'],
  ESP: ['San Bastion', 'Costa Dorada', 'Puerto Ceniza', 'Santa Marina', 'San Telmo', 'Villa del Sol', 'Puerto Luna', 'La Candelaria', 'Santo Tomé', 'Isla Brava', 'San Jacinto', 'Punta Alegre', 'Río Claro', 'Santa Inés', 'El Rosario', 'Puerto Espina', 'San Lázaro', 'Villa Roja', 'La Merced', 'Mirador', 'Arenal'],
  HOL: ['Forte Zeeland', 'Molhe de Laranjas', 'Vila das Especiarias', 'Nieuwhaven', 'Oranjeburg', 'Windhaven', 'Groendijk', 'Porto Kruger', 'Zoutkamp', 'Blauwbaai', 'Vlissehoek', 'Kaap Stil', 'Rietvoort', 'Tulpenburg', 'Noordkaap', 'Zandhoek', 'Meerwijk', 'Klipstad', 'Porto Haan', 'Duinveld', 'Waterkant'],
  FRA: ['Port-Lumière', 'Fort-Bleu', 'Anse d’Argent', 'Beaumont', 'La Rochette', 'Port-Coquille', 'Sainte-Odile', 'Belle-Anse', 'Cap Rouge', 'Montclair', 'Fort-Dauphine', 'Rivage', 'Saint-Malou', 'Port-Cendre', 'La Perle', 'Chantelune', 'Vieux-Port', 'Saint-Rémy', 'Clairval', 'Baie Douce', 'Fort-Soleil']
}, REFU = ['Toca do Corvo', 'Covil do Lobo', 'Ninho da Serpente', 'Boca do Inferno', 'Porto Sem Lei', 'Refúgio da Caveira', 'Gruta Negra', 'Ilha Perdida'];
const ALLC = []; // dados fixos de todas as cidades do mundo, índice = região * 13 + n
{ const at = { ENG: 0, ESP: 0, HOL: 0, FRA: 0 }, K = ['ENG', 'ESP', 'HOL', 'FRA'], GG = ['food', 'sugar', 'spice']; RG.slice(0, 8).forEach((R, r) => { const q = seedR(500 + r); if (r === 0) { CT0.forEach((c, k) => ALLC.push({ i: k, r, k, n: c[0], nat: c[1], size: c[2], gar: c[3], make: c[4], want: c[5], hx: c[6], hy: c[7] })); return; }
  const dom = K[r % 4], sz = [r % 2 ? 4 : 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]; for (let k = 0; k < 12; k++) { const nat = k === 0 ? dom : K[(k + r) % 4], mk = GG[(k + r) % 3], wt = GG[(k + r + 1 + (k >> 2) % 2) % 3], s = sz[k]; ALLC.push({ i: r * 13 + k, r, k, n: NAMES_C[nat][at[nat]++ % 21], nat, size: s, gar: Math.round([0, 34, 74, 155, 230][s] * (1 + R.tier * .13) * (.9 + q() * .2)), make: mk, want: wt === mk ? GG[(GG.indexOf(mk) + 1) % 3] : wt }); }
  ALLC.push({ i: r * 13 + 12, r, k: 12, n: REFU[r], nat: 'PIR', size: 2, gar: Math.round(90 * (1 + R.tier * .13)), make: 'food', want: 'sugar' }); }); }
/* --- mais 56 cidades: grupos de vizinhas e portos isolados. Entram no fim da lista para não mexer nos jogos salvos --- */
const NEWC = [["Port-Sable", "FRA", 3, "food", "sugar"], ["Haarhaven", "HOL", 2, "food", "spice"], ["Porto Hollis", "ENG", 2, "sugar", "food"], ["Redmarsh", "ENG", 2, "food", "sugar"], ["Sainte-Luce", "FRA", 1, "spice", "sugar"], ["Puerto Fino", "ESP", 1, "sugar", "food"], ["Steenwijk", "HOL", 1, "sugar", "spice"], ["Ironbay", "ENG", 3, "sugar", "spice"], ["La Tortuette", "FRA", 2, "spice", "food"], ["Swanport", "ENG", 2, "food", "sugar"], ["Santa Brígida", "ESP", 2, "sugar", "spice"], ["El Salto", "ESP", 1, "food", "sugar"], ["Cap Doré", "FRA", 1, "sugar", "spice"], ["Oude Haven", "HOL", 1, "spice", "sugar"], ["Zilverbaai", "HOL", 3, "spice", "food"], ["Greywater", "ENG", 2, "spice", "food"], ["San Cristóbal", "ESP", 2, "sugar", "spice"], ["Pembury", "ENG", 2, "spice", "food"], ["Beauport", "FRA", 1, "sugar", "spice"], ["La Herradura", "ESP", 1, "spice", "food"], ["Molendam", "HOL", 1, "spice", "sugar"], ["Villa Nácar", "ESP", 3, "food", "sugar"], ["L’Escale", "FRA", 2, "sugar", "food"], ["Cold Harbour", "ENG", 2, "food", "sugar"], ["Kraaiennest", "HOL", 2, "food", "sugar"], ["Punta Negra", "ESP", 1, "spice", "sugar"], ["Loosdijk", "HOL", 1, "sugar", "food"], ["Mont-Corail", "FRA", 1, "spice", "food"], ["Roche-Noire", "FRA", 3, "sugar", "spice"], ["Porto Visser", "HOL", 2, "food", "sugar"], ["Forte Langley", "ENG", 2, "spice", "food"], ["Merrow", "ENG", 2, "sugar", "spice"], ["Saint-Aubin", "FRA", 1, "spice", "sugar"], ["San Roque", "ESP", 1, "sugar", "spice"], ["Walcheren", "HOL", 1, "spice", "food"], ["Oakhaven", "ENG", 3, "spice", "food"], ["Port-Miel", "FRA", 2, "spice", "food"], ["Las Palomas", "ESP", 2, "food", "spice"], ["Fort-Carillon", "FRA", 2, "spice", "food"], ["Tidewell", "ENG", 1, "spice", "food"], ["Nieuw Delft", "HOL", 1, "spice", "food"], ["Puerto Abrigo", "ESP", 1, "spice", "sugar"], ["Schelpenburg", "HOL", 3, "food", "sugar"], ["Crowhurst", "ENG", 2, "spice", "food"], ["Santa Rita", "ESP", 2, "sugar", "spice"], ["Bell Rock", "ENG", 2, "food", "sugar"], ["Bois-Joli", "FRA", 1, "food", "sugar"], ["Goudkust", "HOL", 1, "sugar", "food"], ["El Farallón", "ESP", 1, "spice", "sugar"], ["Costa Mansa", "ESP", 3, "sugar", "spice"], ["Regenvoort", "HOL", 2, "food", "sugar"], ["Grand-Anse", "FRA", 2, "sugar", "spice"], ["Lamarée", "FRA", 2, "sugar", "spice"], ["Holloway", "ENG", 1, "sugar", "food"], ["Boomgaard", "HOL", 1, "spice", "food"], ["San Felipe", "ESP", 1, "sugar", "spice"]];
NEWC.forEach((c, n) => { const r = n / 7 | 0, k = 13 + n % 7, R = RG[r]; ALLC.push({ i: 104 + n, r, k, n: c[0], nat: c[1], size: c[2], gar: Math.round([0, 34, 74, 155, 230][c[2]] * (1 + R.tier * .13)), make: c[3], want: c[4] }); });
/* posição de cada cidade no seu mar, na ordem da lista */
const POSC = [[1449,2148],[1900,945],[4105,1880],[5953,3084],[4150,3650],[2327,4818],[8406,2382],[7113,850],[7417,4084],[3636,5797],[4973,1485],[8206,5982],[7346,5384],[8521,2919],[7216,4443],[1692,861],[3546,4926],[1282,5007],[1673,2761],[5444,1032],[9083,912],[5856,3026],[3091,2117],[7162,985],[5068,4540],[964,4240],[8521,836],[6827,4667],[3539,2209],[5904,2477],[1299,635],[1990,5294],[8827,5026],[5131,3885],[3557,3858],[969,3119],[4995,1008],[5432,5516],[6986,412],[6070,4428],[6879,5081],[3514,3316],[1408,2075],[1123,5372],[4726,2130],[7394,999],[7448,2656],[9039,4082],[3900,4827],[5657,527],[5718,5136],[2008,1830],[1914,3135],[8483,1585],[5460,2388],[6441,4945],[6253,921],[3754,5559],[2209.6,4632.3],[3035,401],[3458,2702],[9138,5599],[4820,4215],[8478,3147],[4582,439],[4864,911],[6228,4761],[1384,1069],[8206,2219],[2613,5062],[9129,4972],[6188,2255],[4638,5734],[2576,2324],[4384,4053],[584,4634],[7560,5984],[7222,1092],[3590,2524],[1683,5649],[3803,5078],[7703,5480],[8150,670],[6142,4310],[2447,648],[6202,1399],[8457,2327],[4272,603],[8955,4082],[1000,2497],[6123,6054],[7151,5474],[9236,4868],[2437,5387],[8339,2838],[4868,2769],[562,4766],[6604,3029],[939,3194],[6529,751],[2340,1095],[8882,544],[5294,4692],[5019,920],[8780,4791],[2210,1827],[2953,5755],[454,3169],[8739,2815],[3859,1067],[7113,4586],[2590,3883],[7657,4767],[5810,3518],[4063,3234],[4450,4790],[7990,3161],[8386,947],[405,1485],[5286,2025],[2767,2087],[7539,3227],[4960,5025],[8121,1533],[8441,5525],[4638,3690],[7301,2011],[983,1347],[2363,3096],[5285,1663],[1840,5186],[8480,3989],[2404,1597],[3802,3225],[4300,4810],[7082,3082],[6795,495],[6727,5662],[8448,2187],[3130,972],[4359,3483],[5277,5661],[2816,3661],[4973,1524],[8427,1616],[6858,1975],[972,4072],[8711,1601],[1174,5587],[3453,3878],[3376,2039],[6027,2182],[6064,4917],[1244,353],[7106,622],[2681,1866],[3073,3094],[5881,2843],[8781,4714],[6604,5306]];
ALLC.forEach((c, i) => { [c.hx, c.hy] = POSC[i]; });
/* --- os 4 mares do sul: 80 cidades, no fim da lista --- */
const SOUTHC = [[8,"Ijshaven","HOL",4,"spice","food",[4863,1466]],[8,"Port-Glace","FRA",3,"food","sugar",[5906,2329]],[8,"Porto Graham","ENG",3,"sugar","spice",[6262,4324]],[8,"Puerto Escarcha","ESP",3,"spice","food",[3597,874]],[8,"Frostmere","ENG",2,"food","spice",[2656,2152]],[8,"Blanchefort","FRA",2,"sugar","food",[1912,3665]],[8,"Winterdam","HOL",2,"spice","sugar",[527,3598]],[8,"Santa Nieve","ESP",2,"food","spice",[2634,5053]],[8,"Widow Bay","ENG",2,"sugar","spice",[5788,5733]],[8,"Cap Gelé","FRA",1,"spice","food",[509,2060]],[8,"Koudwijk","HOL",1,"food","sugar",[3856,4368]],[8,"Punta Muda","ESP",1,"sugar","spice",[1022,5282]],[8,"Toca do Urso Cego","PIR",2,"food","sugar",[7703,1728]],[8,"Sainte-Neige","FRA",2,"spice","food",[3322,1632]],[8,"Sneeuwbaai","HOL",2,"spice","food",[2615,1252]],[8,"San Hielo","ESP",1,"sugar","spice",[7047,4676]],[8,"Greyhollow","ENG",1,"food","sugar",[7739,2350]],[8,"Port-Épave","FRA",1,"food","sugar",[4637,4539]],[8,"Wrakkenburg","HOL",1,"sugar","spice",[6884,3832]],[8,"Icewatch","ENG",1,"sugar","spice",[6298,4806]],[9,"Brumeval","FRA",4,"food","sugar",[5003,1732]],[9,"Porto Mallory","ENG",3,"sugar","spice",[4288,3318]],[9,"Villa Ancla","ESP",3,"spice","food",[5806,4276]],[9,"Driftwood","ENG",3,"food","sugar",[7336,5456]],[9,"Anse-Noyée","FRA",2,"sugar","food",[3882,433]],[9,"Nieuw Hoorn","HOL",2,"spice","sugar",[2265,1137]],[9,"Puerto Viudas","ESP",2,"food","spice",[8956,5279]],[9,"Saltgrave","ENG",2,"sugar","food",[510,647]],[9,"Saint-Écueil","FRA",2,"spice","food",[1270,2781]],[9,"Zeegraf","HOL",1,"food","sugar",[6849,3360]],[9,"San Náufrago","ESP",1,"sugar","spice",[8535,2748]],[9,"Northam","ENG",1,"spice","food",[7140,1901]],[9,"Taverna dos Afogados","PIR",2,"food","sugar",[9012,1242]],[9,"La Vague","FRA",2,"spice","sugar",[1843,1630]],[9,"Mistdijk","HOL",2,"spice","food",[5086,4351]],[9,"Las Velas","ESP",1,"sugar","spice",[3837,4072]],[9,"Hollow Reef","ENG",1,"food","sugar",[4572,1062]],[9,"Ankerplaats","HOL",1,"food","sugar",[5041,2596]],[9,"Cabo Perdido","ESP",1,"food","sugar",[5114,3397]],[9,"Fort-Corbeau","FRA",1,"spice","food",[899,3305]],[10,"Giantsfoot","ENG",4,"sugar","spice",[4688,1497]],[10,"Santa Bruma","ESP",3,"spice","food",[6472,871]],[10,"Palingkaap","HOL",3,"food","sugar",[4893,3280]],[10,"Mont-Géant","FRA",3,"sugar","spice",[3390,3559]],[10,"Reuzenstad","HOL",2,"spice","sugar",[6751,3990]],[10,"Montegrande","ESP",2,"food","spice",[1844,3845]],[10,"Rosemoor","ENG",2,"sugar","food",[2778,5304]],[10,"Valfleuri","FRA",2,"spice","sugar",[1263,2092]],[10,"Bloesemdam","HOL",2,"food","sugar",[6054,2306]],[10,"Villa Rosales","ESP",1,"sugar","spice",[907,5955]],[10,"Stonebrow","ENG",1,"spice","food",[8119,2802]],[10,"Roc-Rose","FRA",1,"food","sugar",[7231,5252]],[10,"Caverna do Gigante","PIR",2,"food","sugar",[4534,5625]],[10,"Steenhart","HOL",2,"food","spice",[2269,4341]],[10,"Porto Ellery","ENG",2,"food","sugar",[6617,5387]],[10,"San Coloso","ESP",1,"spice","sugar",[1662,2743]],[10,"Hoogwater","HOL",1,"spice","food",[3751,5791]],[10,"La Cascada","ESP",1,"spice","sugar",[1148,1481]],[10,"Cloudwick","ENG",1,"spice","sugar",[1395,996]],[10,"La Cime","FRA",1,"spice","sugar",[2336,2929]],[11,"Peña Alta","ESP",4,"spice","food",[4635,1316]],[11,"Roosendijk","HOL",3,"food","sugar",[6267,1773]],[11,"Belle-Chute","FRA",3,"sugar","spice",[3020,2201]],[11,"Kristalhaven","HOL",3,"spice","food",[7131,388]],[11,"Puerto Ocaso","ESP",2,"food","spice",[4430,2862]],[11,"Lastlight","ENG",2,"sugar","food",[3487,4635]],[11,"Port-Violet","FRA",2,"spice","sugar",[5079,4621]],[11,"Avondkust","HOL",2,"food","spice",[8759,1170]],[11,"Santa Violeta","ESP",2,"sugar","spice",[1997,5290]],[11,"Duskford","ENG",1,"spice","food",[597,5581]],[11,"Crépuscule","FRA",1,"food","sugar",[2318,3897]],[11,"Paarswijk","HOL",1,"sugar","spice",[6549,5165]],[11,"Ninho do Último Corvo","PIR",2,"food","sugar",[7567,2631]],[11,"Violet Keep","ENG",2,"sugar","spice",[2753,2870]],[11,"Bout-du-Monde","FRA",2,"spice","food",[929,5998]],[11,"Eindpunt","HOL",1,"spice","food",[3904,1671]],[11,"Finisterra","ESP",1,"food","spice",[8946,491]],[11,"Edgewater","ENG",1,"spice","food",[3435,1208]],[11,"El Último","ESP",1,"sugar","spice",[2511,1995]],[11,"Fort-Étoile","FRA",1,"sugar","spice",[6020,5369]]];
SOUTHC.forEach((c, n) => ALLC.push({ i: 160 + n, r: c[0], k: n % 20, n: c[1], nat: c[2], size: c[3], gar: 0, make: c[4], want: c[5], hx: c[6][0], hy: c[6][1] }));
/* guarnição de base: cidade grande é osso */
ALLC.forEach(c => { c.gar = Math.round([0, 52, 150, 360, 690][c.size] * (c.nat === 'PIR' ? .8 : 1) * (1 + RG[c.r].tier * .05) * (.92 + ih(c.i, 77) * .16)); });
'use strict';
/* ===== SÍNTESE =====
   Nenhum arquivo de áudio: aço, madeira, pólvora, água, vozes e cordas são calculados aqui,
   dentro do worker, e entregues prontos como amostras. */
const mkSyn = SR => {
    const R = Math.random, rr = (a, b) => a + R() * (b - a), PI2 = Math.PI * 2;
    /* --- ferramentas --- */
    class SV { constructor() { this.l = this.b = this.h = 0; } t(x, f, q) { const g = 2 * Math.sin(Math.PI * Math.min(f, SR / 6.6) / SR); this.h = x - this.l - q * this.b; this.b += g * this.h; this.l += g * this.b; return this; } }
    const nz = () => R() * 2 - 1, rd = (d, f) => { const n = d * SR | 0, a = new Float32Array(n); f(a, n); return a; }, norm = (a, p = .92) => { let m = 1e-6; for (const x of a) if (Math.abs(x) > m) m = Math.abs(x); const k = p / m, n = a.length, e = Math.min(n, SR * .02 | 0); for (let i = 0; i < n; i++) a[i] *= k * (i > n - e ? (n - i) / e : 1); return a; };
    const modal = (a, parts, o = 0) => { for (const [f, d, v] of parts) { const w = PI2 * f / SR, k = Math.exp(-1 / (d * SR)); let e = v, p = R() * 6; const c = 2 * Math.cos(w); let y1 = Math.sin(p - w), y2 = Math.sin(p - 2 * w); for (let i = o; i < a.length && e > .0004; i++) { const y = c * y1 - y2; y2 = y1; y1 = y; a[i] += y * e; e *= k; } } };
    const toBuf = (a, b) => b ? [a, b] : [a];
    const loopify = (a, f) => { const n = a.length - f, o = a.slice(0, n); for (let i = 0; i < f; i++) { const k = i / f; o[i] = a[i] * Math.sqrt(k) + a[n + i] * Math.sqrt(1 - k); } return o; };

    /* --- receitas: cada uma gera variações diferentes --- */
    const gun = (d, lo, hi, tail, cr) => norm(rd(d, a => { const s = new SV(), s2 = new SV(), hp = new SV(); let ph = 0, br = 0; const f0 = rr(.92, 1.08); for (let i = 0; i < a.length; i++) { const t = i / SR, n = nz(); ph += PI2 * (lo + (hi - lo) * Math.exp(-t * 17)) * f0 / SR; br = (br + n * .06) / 1.012; const blast = s.t(n, 330 + 4600 * Math.exp(-t * 9), .75).l * Math.exp(-t * 5.2) * 1.9, body = Math.tanh(Math.sin(ph) * 3.2 + .5) * Math.exp(-t * 6.2) * .62, crk = hp.t(n, 2600, 1).h * Math.exp(-t * 85) * cr, tl = s2.t(br + n * .05, 420 + 160 * Math.sin(t * 9), .6).l * tail * Math.exp(-t * 1.9) * Math.min(1, t * 9); a[i] = Math.tanh((blast * 1.5 + body + crk + tl) * 1.7); } }));
    const steel = (d, base, ring, dull) => norm(rd(d, a => { const f = base * rr(.9, 1.12), P = [1, 1.483, 2.08, 2.57, 3.14, 3.92, 4.71, 5.6].map((r, i) => [f * r * rr(.985, 1.015), ring * rr(.7, 1.2) / (1 + i * .55), rr(.4, 1) / (1 + i * .35)]); modal(a, [...P, ...P.slice(0, 4).map(p => [p[0] * 1.006, p[1], p[2] * .6])]); const h = new SV(), b = new SV(); for (let i = 0; i < a.length; i++) { const t = i / SR, n = nz(); a[i] = Math.tanh(a[i] * .5 * Math.min(1, t * 1500) + h.t(n, 5200, .7).h * Math.exp(-t * 240) * .9 + b.t(n, 3200 + 3800 * Math.min(1, t * 9), .22).b * Math.exp(-t * 26) * .28 + Math.sin(PI2 * dull * t) * Math.exp(-t * 48) * .6); } }));
    const whoosh = (d, lo, hi, q) => norm(rd(d, a => { const s = new SV(), s2 = new SV(), pk = rr(.38, .52); for (let i = 0; i < a.length; i++) { const k = i / a.length, e = Math.pow(Math.sin(Math.PI * Math.pow(k, Math.log(.5) / Math.log(pk))), 2.4), f = lo + (hi - lo) * e, n = nz(); a[i] = (s.t(n, f, q).b + s2.t(n, f * 2.3, q * 1.6).b * .35) * e; } }));
    const VOW = [[[730, 1], [1130, .5], [2500, .22]], [[590, 1], [900, .55], [2420, .18]], [[640, 1], [1450, .45], [2550, .25]], [[480, 1], [1050, .4], [2350, .2]]];
    const voice = (d, f0, f1, vw, rough) => norm(rd(d, a => { const F = VOW[vw % 4].map(v => [v[0] * rr(.93, 1.07), v[1], new SV()]); let ph = 0, jit = 0, lp = 0; const hs = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length, t = i / SR; jit += (nz() * .02 - jit * .002); const f = (f0 + (f1 - f0) * k + 26 * Math.sin(Math.min(1, k * 3) * Math.PI)) * (1 + jit * .05); ph += f / SR; ph -= Math.floor(ph); const g = ph < .42 ? Math.sin(Math.PI * ph / .42) : -Math.exp(-(ph - .42) * 30) * .9, src = g * (1 + nz() * rough) + nz() * .11; lp += (src - lp) * .42; let y = 0; for (const v of F) y += v[2].t(lp, v[0] * (1 + .12 * (1 - k)), .13).b * v[1]; y += hs.t(nz(), 2800, .8).b * .05; a[i] = Math.tanh(y * 1.5) * Math.min(1, t * 55) * Math.pow(1 - k, 1.15); } }));
    const splashB = (d, big) => norm(rd(d, a => { const s = new SV(), h = new SV(); for (let i = 0; i < a.length; i++) { const t = i / SR, n = nz(); a[i] = s.t(n, 420 + 2600 * Math.exp(-t * 5) * big, .75).l * Math.min(1, t * 60) * Math.exp(-t * 4.4) + h.t(n, 4200, .8).h * .24 * Math.exp(-t * 6.5) * Math.min(1, t * 22); } for (let k = 0; k < 16 * big; k++) { const o = (.05 + R() * (d - .2)) * SR | 0, f = rr(700, 2400), v = rr(.04, .15) * (1 - o / a.length); for (let i = 0; i < SR * .05 && o + i < a.length; i++) { const t = i / SR; a[o + i] += Math.sin(PI2 * (f + f * 9 * t) * t) * Math.exp(-t * 75) * v; } } }));
    const woodB = (d, w) => norm(rd(d, a => { const th = new SV(); let ph = 0; for (let i = 0; i < a.length; i++) { const t = i / SR; ph += PI2 * (62 + 110 * Math.exp(-t * 34)) / SR; a[i] = Math.tanh(Math.sin(ph) * 2) * Math.exp(-t * 19) * .55 + th.t(nz(), 2300 * Math.exp(-t * 16) + 260, .6).l * Math.exp(-t * 14) * 1.3; } for (let k = 0; k < 7 * w; k++) { const o = Math.pow(R(), 1.8) * d * .75 * SR | 0; modal(a, [[rr(380, 760), .02, rr(.4, .9)], [rr(900, 1900), .015, rr(.35, .75)], [rr(2200, 3900), .009, rr(.2, .5)]], o); const c = new SV(); for (let i = 0; i < SR * .02 && o + i < a.length; i++) a[o + i] += c.t(nz(), 2400, .6).b * Math.exp(-i / SR * 230) * rr(.3, .6); } for (let i = 0; i < a.length; i++) a[i] = Math.tanh(a[i] * 1.3); }));
    const coinB = () => norm(rd(.75, a => { const n = 2 + (R() * 3 | 0); for (let k = 0; k < n; k++) { const f = rr(3300, 4700); modal(a, [[f, .13, .6], [f * 1.51, .1, .5], [f * 2.36, .07, .34], [f * 3.02, .04, .2], [f * .52, .03, .18]], (k * rr(.045, .085) + .001) * SR | 0); } const l = new SV(); for (let i = 0; i < a.length; i++) a[i] = l.t(a[i], 6200, .9).l; }), .7);
    const thump = (f0, f1, dk, nf, na, d) => norm(rd(d, a => { const s = new SV(); let ph = 0; for (let i = 0; i < a.length; i++) { const t = i / SR; ph += PI2 * (f1 + (f0 - f1) * Math.exp(-t * 30)) / SR; a[i] = Math.tanh((Math.tanh(Math.sin(ph) * 2.4 + .35) * Math.exp(-t * dk) * .75 + s.t(nz(), nf * 1.5, .7).l * Math.exp(-t * dk * 2.6) * na * 1.5) * 1.3); } }));
    const RC = {
      boom: [4, () => gun(2.1, 36, 175, 3.2, .8)], far: [3, () => { const a = gun(2.3, 34, 110, 5, .1), s = new SV(); for (let i = 0; i < a.length; i++) a[i] = s.t(a[i], 420, .8).l; return norm(a); }], pistol: [3, () => gun(.9, 70, 340, .9, 1.7)], explode: [2, () => { const a = gun(3.1, 27, 130, 6, 1), b = woodB(1.6, 3); for (let i = 0; i < b.length; i++) a[i + (SR * .09 | 0)] += b[i] * .4; return norm(a); }],
      thunder: [2, () => norm(rd(4.6, a => { const s = new SV(), c = new SV(); let br = 0; for (let i = 0; i < a.length; i++) { const t = i / SR, n = nz(); br = (br + n * .05) / 1.008; const roll = .55 + .45 * Math.sin(t * 5.1 + Math.sin(t * 2.3) * 3); a[i] = Math.tanh(s.t(br + n * .02, 330 + 420 * Math.exp(-t), .7).l * 7 * Math.exp(-t * .75) * roll * Math.min(1, t * 7) + c.t(n, 1500 * Math.exp(-t * 4) + 200, .8).l * Math.exp(-t * 5) * .9); } }))],
      hit: [5, () => woodB(.7, 1)], flesh: [5, () => { const a = thump(170, 55, 17, 1100, 1.4, .3), s = new SV(); for (let i = 0; i < a.length; i++) a[i] += s.t(nz(), 1300, .5).b * Math.exp(-i / SR * 34) * 1.7; return norm(a); }],
      splash: [4, () => splashB(1.2, 1)], bigsplash: [2, () => splashB(1.9, 1.7)], clang: [7, () => steel(.95, rr(1500, 2500), .16, 330)], parry: [3, () => steel(1.9, rr(1750, 2050), .52, 240)], slash: [6, () => whoosh(rr(.2, .28), 420, rr(1700, 2600), .45)], heavy: [3, () => whoosh(.38, 220, 1250, .5)],
      hurt: [4, () => voice(rr(.26, .38), rr(135, 165), rr(85, 105), R() * 4 | 0, .5)], die: [5, () => voice(rr(.45, .75), rr(150, 200), rr(75, 100), R() * 4 | 0, .65)], shout: [6, () => voice(rr(.3, .55), rr(150, 215), rr(140, 190), R() * 4 | 0, .45)],
      coin: [4, coinB], dig: [4, () => norm(rd(.42, a => { const s = new SV(), m = new SV(); for (let i = 0; i < a.length; i++) { const t = i / SR, gr = R() < .05 ? 1.6 : .5; a[i] = s.t(nz() * gr, 1500 * Math.exp(-t * 7) + 320, .55).b * Math.min(1, t * 80) * Math.exp(-t * 9) + m.t(nz(), 4100, .12).b * .1 * Math.exp(-t * 30); } }))],
      step: [6, () => { const a = thump(190, 95, 40, 2100, 1.6, .13); return norm(a, .8); }], sand: [5, () => norm(rd(.17, a => { const s = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length; a[i] = s.t(nz() * (R() < .15 ? 1.8 : .5), 1900, .8).b * Math.pow(Math.sin(k * Math.PI), 1.5); } }), .7)],
      tap: [3, () => norm(rd(.09, a => { modal(a, [[rr(1050, 1200), .012, .8], [rr(2100, 2500), .007, .4], [420, .018, .6]]); }), .7)], page: [3, () => norm(rd(.36, a => { const s = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length, fl = .5 + .5 * Math.sin(k * 62 + Math.sin(k * 21) * 5); a[i] = s.t(nz(), 2600 + 2400 * k, .7).b * Math.pow(Math.sin(k * Math.PI), 1.3) * (.35 + .65 * fl); } }), .6)],
      draw: [2, () => norm(rd(.42, a => { const s = new SV(), s2 = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length; a[i] = (s.t(nz(), 2300 + 2600 * k, .05).b * .5 + s2.t(nz(), 3900 + 3000 * k, .05).b * .4) * Math.pow(k, 1.4) * (k > .82 ? (1 - k) / .18 : 1); } modal(a, [[2950, .09, .16], [4400, .07, .12]], a.length * .6 | 0); }), .8)],
      hammer: [2, () => norm(rd(.95, a => { for (let k = 0; k < 3; k++) { const o = (k * .27 + rr(0, .02)) * SR | 0, v = [.8, .7, 1][k]; modal(a, [[rr(430, 470), .035, v], [980, .02, v * .6], [2250, .012, v * .5], [3700, .03, v * .18]], o); const b = thump(150, 85, 26, 900, .8, .2); for (let i = 0; i < b.length && o + i < a.length; i++) a[o + i] += b[i] * v; } }))],
      cheer: [2, () => { const n = 2.3 * SR | 0, a = new Float32Array(n); for (let k = 0; k < 15; k++) { const b = voice(rr(.7, 1.5), rr(140, 230), rr(170, 260), R() * 4 | 0, .4), o = rr(0, .7) * SR | 0, v = rr(.25, .6); for (let i = 0; i < b.length && o + i < n; i++) a[o + i] += b[i] * v; } const s = new SV(); for (let i = 0; i < n; i++) a[i] = s.t(a[i], 2400, .9).l; return norm(a); }],
      bell: [1, () => norm(rd(3.2, a => { for (const [o, v] of [[0, 1], [.34, .8]]) modal(a, [.5, 1, 1.19, 1.5, 2, 2.52, 2.66, 3.01, 4.17, 5.43].map((r, i) => [742 * r, [1.5, 1.3, .9, .7, .8, .5, .4, .32, .2, .12][i], v * [.5, 1, .55, .35, .7, .3, .3, .25, .18, .12][i]]), o * SR | 0); }))],
      perf: [1, () => norm(rd(.7, a => { modal(a, [[1480, .012, 1], [620, .02, .8]]); modal(a, [[1318, .2, .5], [1976, .17, .5], [2637, .13, .4], [3951, .07, .2]], SR * .055 | 0); }), .8)], jam: [2, () => norm(rd(.3, a => { modal(a, [[210, .035, 1], [390, .025, .7], [1130, .012, .4]]); modal(a, [[180, .03, .7], [820, .012, .4]], SR * .07 | 0); }), .8)],
      gull: [4, () => norm(rd(rr(.9, 1.4), a => { let ph = 0; const n = 3 + (R() * 3 | 0), s = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length * n, q = k % 1, e = Math.pow(Math.sin(Math.PI * Math.min(1, q * 1.25)), 1.4) * (q < .8 ? 1 : 0) * (1 - k / n * .55); ph += (1050 + 720 * Math.sin(Math.PI * Math.pow(q, .55)) - k * 40) / SR; const x = Math.sin(PI2 * ph) + .55 * Math.sin(PI2 * ph * 2) + .3 * Math.sin(PI2 * ph * 3) + nz() * .1; a[i] = s.t(x, 2300, .7).b * e; } }), .7)],
      creak: [4, () => norm(rd(rr(.7, 1.3), a => { let ph = 0; const f = [rr(330, 520), rr(720, 980), rr(1300, 1700)], S = f.map(() => new SV()), up = rr(24, 34), hi = rr(50, 88); for (let i = 0; i < a.length; i++) { const k = i / a.length; ph += (up + (hi - up) * Math.sin(k * Math.PI) + nz() * 4) / SR; let p = 0; if (ph > 1) { ph -= 1; p = rr(.6, 1); } a[i] = (S[0].t(p, f[0], .06).b + S[1].t(p, f[1], .07).b * .6 + S[2].t(p, f[2], .1).b * .3) * Math.pow(Math.sin(k * Math.PI), .8); } }), .7)],
      bird: [4, () => norm(rd(rr(.5, 1), a => { const n = 2 + (R() * 4 | 0), b = rr(2500, 3700); for (let c = 0; c < n; c++) { const o = c * a.length / n | 0, d = SR * rr(.06, .13) | 0, sw = rr(-900, 1200); let ph = 0; for (let i = 0; i < d && o + i < a.length; i++) { const k = i / d; ph += (b + sw * k + 260 * Math.sin(k * 25)) / SR; a[o + i] += Math.sin(PI2 * ph) * Math.sin(k * Math.PI); } } }), .55)],
      cricket: [2, () => norm(rd(1.1, a => { for (let c = 0; c < 9; c++) { const o = c * .055 * SR + (c > 4 ? .35 * SR : 0) | 0; for (let i = 0; i < SR * .03 && o + i < a.length; i++) a[o + i] += Math.sin(PI2 * 4300 * i / SR) * Math.sin(i / (SR * .03) * Math.PI); } }), .5)],
      taiko: [3, () => { const a = thump(118, 50, 5.4, 700, 1.1, 1.1), s = new SV(); for (let i = 0; i < a.length; i++) a[i] += s.t(nz(), 260, .3).b * Math.exp(-i / SR * 9) * .12; return norm(a); }], drum: [4, () => thump(235, 108, 13, 1500, .9, .42)], rim: [3, () => norm(rd(.12, a => modal(a, [[rr(760, 860), .014, 1], [1720, .01, .6], [2900, .005, .4]])), .8)], shk: [4, () => norm(rd(.09, a => { const s = new SV(); for (let i = 0; i < a.length; i++) { const k = i / a.length; a[i] = s.t(nz(), 5200, .8).h * Math.sin(k * Math.PI) * (1 - k); } }), .6)]
    };
    const swell = (d, f) => { const mkc = off => loopify(rd(d + 1, (a, n) => { const s = new SV(), h = new SV(); let br = 0; for (let i = 0; i < n; i++) { const t = i / SR; a[i] = f(t, nz(), s, h, off); } }), SR | 0); const a = mkc(0), b = mkc(1.7); let m = 0; for (const x of a) m = Math.max(m, Math.abs(x)); for (let i = 0; i < a.length; i++) { a[i] /= m; b[i] /= m; } return toBuf(a, b); };
    const LR = {
      sea: () => swell(15, (t, n, s, h, o) => { const w = Math.pow(.5 + .5 * Math.sin(PI2 * (t + o) / 7.5), 2.2) + .55 * Math.pow(.5 + .5 * Math.sin(PI2 * (t + o) / 5 + 2), 3); return s.t(n, 260 + 700 * w, .95).l * (.28 + .5 * w) + h.t(n, 3600, .9).h * .06 * w * w; }), wind: () => swell(12, (t, n, s, h, o) => { const w = .5 + .28 * Math.sin(PI2 * (t + o) / 6) + .22 * Math.sin(PI2 * (t + o) / 4 + 1); return s.t(n, 230 + 420 * w, .28).b * (.2 + w * .8) + h.t(n, 900 + 500 * w, .2).b * .14 * w; }),
      rain: () => swell(6, (t, n, s, h) => h.t(n, 2400, .9).h * .35 + s.t(n, 900, .9).l * .3 + (R() < .0009 ? nz() * 1.2 : 0)),
      crowd: () => { const mk1 = () => { const n = 11 * SR | 0, a = new Float32Array(n), put = (b, o, v, r) => { for (let i = 0; i / r < b.length - 1 && i < n; i++) { const p = i * r, k = p | 0; if (k + 1 >= b.length) break; a[(o + i) % n] += (b[k] + (b[k + 1] - b[k]) * (p - k)) * v; } }; for (let i = 0; i < 40; i++) put(voice(rr(.3, .9), rr(120, 220), rr(110, 190), R() * 4 | 0, .6), R() * n | 0, rr(.12, .42), rr(.85, 1.2)); for (let i = 0; i < 34; i++) put(steel(.6, rr(1500, 2700), .12, 300), R() * n | 0, rr(.05, .2), rr(.8, 1.2)); for (let i = 0; i < 26; i++) put(thump(130, 60, 24, 900, 1, .25), R() * n | 0, rr(.08, .24), rr(.8, 1.2)); const s = new SV(), d = [], L = SR * .083 | 0, L2 = SR * .127 | 0; for (let i = 0; i < n; i++) a[i] = s.t(a[i], 2100, .95).l; const o = a.slice(); for (let i = 0; i < n; i++) o[i] = a[i] + .42 * a[(i - L + n) % n] + .3 * a[(i - L2 + n) % n]; return norm(o); }; return toBuf(mk1(), mk1()); },
      murmur: () => { const n = 9 * SR | 0, a = new Float32Array(n); for (let k = 0; k < 46; k++) { const b = voice(rr(.25, .7), rr(100, 210), rr(95, 200), R() * 4 | 0, .15), o = R() * n | 0, v = rr(.1, .4); for (let i = 0; i < b.length; i++) a[(o + i) % n] += b[i] * v; } const s = new SV(); for (let i = 0; i < n; i++) a[i] = s.t(a[i], 850, .9).l; return toBuf(norm(a), a); }
    };
    const string = (m, br) => toBuf(norm(rd(m < 45 ? 2.8 : 2.2, a => { const f = 440 * Math.pow(2, (m - 69) / 12), P = SR / f - .38, L = Math.ceil(P) - 1, fr = L + 1 - P, d = new Float32Array(L + 1); let y = 0; for (let i = 0; i <= L; i++) { y += (nz() - y) * br; d[i] = y; } const pk = Math.max(1, L * .18 | 0), e = d.slice(); for (let i = 0; i <= L; i++) d[i] = e[i] - .8 * e[(i + pk) % (L + 1)]; let p = 0, z = 0; const b1 = new SV(), b2 = new SV(), dc = Math.pow(.001, 1 / (f * (m < 50 ? 4.2 : 2.7))); for (let i = 0; i < a.length; i++) { const c = d[p], n1 = d[(p + 1) % (L + 1)], v = c + (n1 - c) * fr; const w = (v * .62 + z * .38) * dc; z = v; d[p] = w; p = (p + 1) % (L + 1); a[i] = v + b1.t(v, 118, .25).b * .5 + b2.t(v, 225, .3).b * .35; } }), .8));
    return { RC, LR, string };
};
const SYN = {}, synAt = sr => SYN[sr] || (SYN[sr] = mkSyn(sr));
/* tipo: s = efeito, l = cama de ambiente, k = corda */
function synth(kind, key) { const sr = kind === 'l' ? 24000 : kind === 'k' ? 32000 : 44100, S = synAt(sr); let r; if (kind === 's') r = S.RC[key][1](); else if (kind === 'l') r = S.LR[key](); else { const [m, b] = key.split('_'); r = S.string(+m, +b); } return { sr, ch: Array.isArray(r) ? r : [r] }; }
const VARS = Object.fromEntries(Object.entries(synAt(44100).RC).map(([k, v]) => [k, v[0]]));
/* gera regiões fora da tela para o jogo nunca travar */
if (typeof document === 'undefined') {
const CC2 = new Map(); let chain = Promise.resolve();
async function ctx(r) { let c = CC2.get(r); if (!c) { c = await buildWorld(r, () => { }, true); if (CC2.size > 1) CC2.delete(CC2.keys().next().value); CC2.set(r, c); } useCtx(c); return c; }
self.onmessage = e => { const m = e.data; if (m.cmd === 'snd') { let o = null; try { o = synth(m.kind, m.key); } catch (x) { } postMessage({ id: m.id, o }, o ? [...new Set(o.ch.map(c => c.buffer))] : []); return; } chain = chain.then(async () => { try { let o; if (m.cmd === 'gen') { const c = await ctx(m.r); o = { r: c.r, SD: c.SD.slice(), EL: c.EL.slice(), VEG: c.VEG.slice(), TEXA: c.TEXA.slice(), TEXB: c.TEXB.slice(), MARKS: c.MARKS, CITY: c.CITY, NAV: c.NAV.slice() }; postMessage({ id: m.id, o }, [o.SD.buffer, o.EL.buffer, o.VEG.buffer, o.TEXA.buffer, o.TEXB.buffer, o.NAV.buffer]); return; } await ctx(m.r); if (m.cmd === 'spot') o = makeSpot(m.avoid, m.near) || makeSpot([]); else if (m.cmd === 'patch') o = makePatch(m.cx, m.cy); postMessage({ id: m.id, o }); } catch (x) { postMessage({ id: m.id, err: String(x && x.stack || x) }); } }); };
}
