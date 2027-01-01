// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// An exact checker. Every number is a pair of whole numbers (top, bottom), so nothing is ever rounded.
// Exact.check('20,000 * 1.609344 = 32,186.88') -> { ok: true, sides: [{n, d}, ...] }
const Exact = (() => {
  const abs = (a) => (a < 0n ? -a : a), gcd = (a, b) => { a = abs(a); b = abs(b); while (b) [a, b] = [b, a % b]; return a; };
  const make = (n, d = 1n) => { if (d === 0n) throw Error('That divides by zero.'); if (d < 0n) { n = -n; d = -d; } const g = gcd(n, d) || 1n; return { n: n / g, d: d / g }; };
  const add = (a, b) => make(a.n * b.d + b.n * a.d, a.d * b.d), sub = (a, b) => make(a.n * b.d - b.n * a.d, a.d * b.d), mul = (a, b) => make(a.n * b.n, a.d * b.d), div = (a, b) => make(a.n * b.d, a.d * b.n), cmp = (a, b) => { const v = a.n * b.d - b.n * a.d; return v < 0n ? -1 : v > 0n ? 1 : 0; };
  const pow = (a, b) => { if (b.d !== 1n) throw Error('Whole powers only. For a root, raise the other side instead.'); let e = b.n; const size = Number(abs(e)); if (size > 4000 || size * Math.max(a.n.toString().length, a.d.toString().length) > 40000) throw Error('That number is too long for this page.'); if (e < 0n) { a = make(a.d, a.n); e = -e; } return { n: a.n ** e, d: a.d ** e }; };
  const clean = (s) => s.replace(/(\d),(?=\d{3}(\D|$))/g, '$1').replace(/(\d),(?=\d{3}(\D|$))/g, '$1').replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/[−–]/g, '-').replace(/≤/g, '<=').replace(/≥/g, '>=').replace(/²/g, '^2').replace(/³/g, '^3').replace(/⁴/g, '^4').replace(/\*\*/g, '^').replace(/(\d)\s*%/g, '$1/100');
  function value(src) {
    const T = clean(src).match(/\d+\.?\d*|\.\d+|[-+*/^()]|\S/g) || []; let i = 0; if (T.length > 400) throw Error('That is too long for this page.');
    const num = (t) => { const [w, f = ''] = t.split('.'); return make(BigInt((w || '0') + f), 10n ** BigInt(f.length)); };
    const atom = () => { const t = T[i++]; if (t === undefined) throw Error('Something is missing at the end.'); if (t === '(') { const v = sum(); if (T[i++] !== ')') throw Error('A bracket is not closed.'); return v; } if (/^[\d.]/.test(t)) return num(t); throw Error(/[a-z√π]/i.test(t) ? 'Only numbers, + − × ÷, brackets and whole powers.' : 'I can’t read the part at “' + t + '”.'); };
    const power = () => { const a = atom(); if (T[i] === '^') { i++; return pow(a, sign()); } return a; }, sign = () => (T[i] === '-' ? (i++, mul(make(-1n), sign())) : T[i] === '+' ? (i++, sign()) : power());
    const term = () => { let a = sign(); while (T[i] === '*' || T[i] === '/') a = T[i++] === '*' ? mul(a, sign()) : div(a, sign()); return a; }, sum = () => { let a = term(); while (T[i] === '+' || T[i] === '-') a = T[i++] === '+' ? add(a, term()) : sub(a, term()); return a; };
    const v = sum(); if (i < T.length) throw Error('I can’t read the part at “' + T[i] + '”.'); return v;
  }
  function check(src) { const P = clean(src).split(/(<=|>=|<|>|=)/); if (P.length < 3) return { ok: null, sides: [value(src)] }; const sides = P.filter((_, i) => i % 2 === 0).map(value); let ok = true; for (let i = 1; i < P.length; i += 2) { const c = cmp(sides[(i - 1) / 2], sides[(i + 1) / 2]); ok = ok && { '=': c === 0, '<': c < 0, '>': c > 0, '<=': c <= 0, '>=': c >= 0 }[P[i]]; } return { ok, sides }; }
  const group = (s) => s.replace(/\B(?=(\d{3})+(?!\d))/g, ',');
  function decimal(v, places = 6) { const s = v.n < 0n ? '−' : '', n = abs(v.n), w = n / v.d; let r = n % v.d, f = ''; if (r && w === 0n) { let k = 0, q = r; while (q * 10n < v.d && k < 400) { q *= 10n; k++; } places = k + 4; if (k > 8) { const e = (n * 10n ** BigInt(k + 4)) / v.d, t = e.toString(); return s + t[0] + '.' + t.slice(1, 4) + ' × 10^−' + (k + 4 - t.length + 1); } } for (let i = 0; i < places && r; i++) { r *= 10n; f += r / v.d; r %= v.d; } return s + group(w.toString()) + (f ? '.' + f : '') + (r ? '…' : ''); }
  const show = (v) => (v.d === 1n ? (v.n < 0n ? '−' : '') + group(abs(v.n).toString()) : v.d.toString().length + v.n.toString().length < 15 ? (v.n < 0n ? '−' : '') + group(abs(v.n).toString()) + '/' + group(v.d.toString()) : decimal(v));
  const html = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/\*/g, '×').replace(/ \/ /g, ' ÷ ').replace(/-/g, '−').replace(/\^\(([^)]*)\)/g, '<sup>$1</sup>').replace(/\^(−?\d+)/g, '<sup>$1</sup>');
  return { make, add, sub, mul, div, cmp, clean, value, check, decimal, show, html };
})();
if (typeof module !== 'undefined') module.exports = Exact;
