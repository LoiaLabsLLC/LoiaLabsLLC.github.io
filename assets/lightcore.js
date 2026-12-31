// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// The sums behind the Light Lab. The page and the tests run this same file.
const Light = (() => {
  const rng = (s) => () => { s |= 0; s = (s + 0x6d2b79f5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const gauss = (r) => { let u = 0; while (!u) u = r(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(6.283185307179586 * r()); };
  const cam = (v) => Math.max(0, Math.min(255, Math.round(v)));                    // a camera writes whole levels, 0 to 255
  const corr = (a, b) => { const n = a.length; let x = 0, y = 0, p = 0, q = 0, c = 0; for (let i = 0; i < n; i++) { x += a[i]; y += b[i]; } x /= n; y /= n; for (let i = 0; i < n; i++) { p += (a[i] - x) ** 2; q += (b[i] - y) ** 2; c += (a[i] - x) * (b[i] - y); } return p && q ? c / Math.sqrt(p * q) : 0; };
  // the greatest common divisor, for exact fractions
  const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  const frac = (n, d) => { const g = gcd(n, d); return [n / g, d / g]; };

  // 1. BLINK. Your lamp goes on, off, on, off. Add the "on" pictures, take away the "off" ones: all that does not blink cancels.
  function blinkAdd(acc, truth, base, amp, sigma, on, r) { for (let i = 0; i < acc.length; i++) acc[i] += (on ? 1 : -1) * cam(base[i] + (on ? amp * truth[i] : 0) + (sigma ? sigma * gauss(r) : 0)); }

  // 2. STRIPE CLOCK. A phone reads its picture row by row, so each row is a later moment. A flickering lamp paints stripes.
  const rowsOf = (f, rowTime, rows, depth, sigma, r, duty) => { const ph = r(); return Float64Array.from({ length: rows }, (_, i) => { const c = (f * rowTime * i + ph) % 1; return cam(128 * (1 + depth * (duty ? (c < duty ? 1 : -1) : Math.sin(6.283185307179586 * c))) + sigma * gauss(r)); }); };
  function cycles(y, lo, hi) {                                                       // how many flickers fit in the picture: the best-fitting wave, no guess needed
    const n = y.length, m = y.reduce((a, b) => a + b, 0) / n; let best = [0, 0];
    const power = (k) => { let c = 0, s = 0, cc = 0, ss = 0, cs = 0; const w = (6.283185307179586 * k) / n; for (let i = 0; i < n; i++) { const a = Math.cos(w * i), b = Math.sin(w * i), v = y[i] - m; c += v * a; s += v * b; cc += a * a; ss += b * b; cs += a * b; } const d = cc * ss - cs * cs; return d > 1e-9 ? (c * c * ss - 2 * c * s * cs + s * s * cc) / d : 0; };
    for (let k = lo; k <= hi; k += .25) { const p = power(k); if (p > best[1]) best = [k, p]; }
    for (let step = .125; step > 1e-5; step /= 2) for (const k of [best[0] - step, best[0] + step]) { const p = power(k); if (k > .2 && p > best[1]) best = [k, p]; }
    let tot = 0; for (const v of y) tot += (v - m) ** 2; return { k: best[0], share: tot ? best[1] / tot : 0 };
  }

  // 3. RAINBOW RULER. The grooves of a disc bend each colour by its own angle. Sine from Pythagoras: no angle is ever needed.
  const GROOVE = { CD: 1600, DVD: 740, 'Blu-ray': 320 };                             // nanometres between grooves
  const wave = (groove, x, L) => (groove * x) / Math.sqrt(x * x + L * L);
  const place = (groove, nm, L) => { const s = nm / groove; return (L * s) / Math.sqrt(1 - s * s); };

  // 4. GLARE. Water bends light by 4/3. At the angle whose tangent is 4/3, a 3-4-5 triangle, one half of the glare is exactly nothing.
  function glare(cosA, n = 4 / 3) { const sinA = Math.sqrt(1 - cosA * cosA), cosB = Math.sqrt(1 - (sinA / n) ** 2); return { s: ((cosA - n * cosB) / (cosA + n * cosB)) ** 2, p: ((n * cosA - cosB) / (n * cosA + cosB)) ** 2 }; }
  function glareExact() { const n = [4n, 3n], c = [3n, 5n], cb = [4n, 5n];           // at that angle the two cosines are 3/5 and 4/5
    const f = (a, b) => { const N = a[0] * b[1] - b[0] * a[1], D = a[0] * b[1] + b[0] * a[1]; return frac(N * N, D * D); };
    return { s: f(c, [n[0] * cb[0], n[1] * cb[1]]), p: f([n[0] * c[0], n[1] * c[1]], cb) }; }

  // 5. NINE COLOURS. A screen can light a thing in red, then green, then blue. Three lights times three camera colours: nine readings, not three.
  const LAM = Array.from({ length: 31 }, (_, i) => 400 + 10 * i), bell = (c, w) => LAM.map((l) => Math.exp(-(((l - c) / w) ** 2) / 2));
  const SCREEN = [bell(622, 14), bell(531, 17), bell(461, 11)], EYE = [bell(600, 38), bell(540, 40), bell(462, 32)];
  const see = (paint, light) => EYE.map((e) => e.reduce((t, v, i) => t + v * light[i] * paint[i], 0));
  const WHITE = LAM.map((_, i) => SCREEN[0][i] + SCREEN[1][i] + SCREEN[2][i]), FULL = Math.max(...see(LAM.map(() => 1), WHITE)), DAY = LAM.map(() => 1), DAYFULL = Math.max(...see(DAY, DAY));
  const read3 = (paint, L = DAY, F = DAYFULL) => see(paint, L).map((v) => (235 * v) / F);
  const read9 = (paint) => SCREEN.flatMap((L) => { const F = Math.max(...see(DAY, L)); return see(paint, L).map((v) => (235 * v) / F); });
  function twin(r) {                                                                 // two paints that look the same by daylight to a camera, and are not
    const smooth = () => { const a = [0, 1, 2, 3, 4, 5].map(() => gauss(r)); return LAM.map((_, i) => a.reduce((t, v, k) => t + v * Math.cos((3.141592653589793 * k * (i + .5)) / 31) / (1 + .25 * k), 0)); };
    const p = smooth().map((v) => .5 + .13 * v); let d = smooth();
    const B = EYE.map((e) => e.slice()); for (let i = 0; i < 3; i++) { for (let j = 0; j < i; j++) { const t = B[i].reduce((q, v, k) => q + v * B[j][k], 0); B[i] = B[i].map((v, k) => v - t * B[j][k]); } const m = Math.sqrt(B[i].reduce((q, v) => q + v * v, 0)); B[i] = B[i].map((v) => v / m); }
    for (const b of B) { const t = d.reduce((q, v, k) => q + v * b[k], 0); d = d.map((v, k) => v - t * b[k]); }      // take out all that the camera's three colours can feel
    let s = .35 / Math.max(...d.map(Math.abs)); const ok = (q) => q.every((v) => v > .02 && v < .98); let q = p.map((v, i) => v + s * d[i]); for (let i = 0; i < 40 && !ok(q); i++) { s *= .85; q = p.map((v, k) => v + s * d[k]); }
    return ok(p) && ok(q) && s * Math.max(...d.map(Math.abs)) > .1 ? [p, q] : twin(r); }

  // 6. LAMP. Four pictures, the lamp on four sides. Left against right gives the slope one way, top against bottom the other. Paint and dirt divide out.
  function slopes(L, R, T, B) { const n = L.length, gx = new Float32Array(n), gy = new Float32Array(n); for (let i = 0; i < n; i++) { gx[i] = (R[i] - L[i]) / (R[i] + L[i] + 8); gy[i] = (B[i] - T[i]) / (B[i] + T[i] + 8); } return { gx, gy }; }

  // 7. AIR. Warm air bends light a little, so the wall behind it seems to shift. How far did each little tile move, in parts of a dot?
  function shifts(a, b, w, h, t) { const gx = Math.floor(w / t), gy = Math.floor(h / t), U = new Float32Array(gx * gy), V = new Float32Array(gx * gy);
    for (let j = 0; j < gy; j++) for (let i = 0; i < gx; i++) { let xx = 0, yy = 0, xy = 0, xt = 0, yt = 0; for (let y = Math.max(1, j * t); y < Math.min(h - 1, j * t + t); y++) for (let x = Math.max(1, i * t); x < Math.min(w - 1, i * t + t); x++) { const k = y * w + x, ix = (a[k + 1] - a[k - 1] + b[k + 1] - b[k - 1]) / 4, iy = (a[k + w] - a[k - w] + b[k + w] - b[k - w]) / 4, it = b[k] - a[k]; xx += ix * ix; yy += iy * iy; xy += ix * iy; xt += ix * it; yt += iy * it; }
      const d = xx * yy - xy * xy; if (d > 1e-3 * (xx + yy) ** 2 && xx + yy > 40) { U[j * gx + i] = (xy * yt - yy * xt) / d; V[j * gx + i] = (xy * xt - xx * yt) / d; } }
    return { gx, gy, U, V }; }
  return { rng, gauss, cam, corr, frac, blinkAdd, rowsOf, cycles, GROOVE, wave, place, glare, glareExact, LAM, SCREEN, EYE, read3, read9, twin, slopes, shifts };
})();
if (typeof module !== 'undefined') module.exports = Light;
