// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// node tools/check.js   // every claim in the sheets must hold, and must fail once one digit in it is changed
const E = require('../assets/exact.js'), M = require('../assets/math.js'); let n = 0, bad = 0, mut = 0, slip = [];
for (const [id, e] of Object.entries({ ...M, ...Object.fromEntries(require('../assets/pencil.js').map((q) => ['story ' + q.id, q])) })) for (const [j, d] of (Array.isArray(e) ? e : [e]).entries()) for (const [w, q] of d.s) { if (!q) continue; n++; let r; try { r = E.check(q); } catch (x) { r = { ok: x.message }; } if (r.ok !== true) { bad++; console.log('FAILS', id, j, q, r.ok, r.sides?.map((v) => E.decimal(v, 9)).join(' | ')); }
  let caught = 0, tries = 0; for (let i = 0; i < q.length; i++) if (/\d/.test(q[i])) { const m = q.slice(0, i) + ((+q[i] + 5) % 10) + q.slice(i + 1); tries++; try { if (E.check(m).ok !== true) caught++; } catch { caught++; } } mut += caught > 0; if (!caught) slip.push(id + ': ' + q); }
console.log(`${n - bad} of ${n} claims hold; ${mut} of ${n} can fail when a digit is changed`, slip);
if (bad || slip.length) process.exit(1);
// Lemma's lessons: what follows from every reply must be true; on her page one line, and only one, must be false, and the fix must mend it
{ const L = require('../assets/lessons.js'), hold = (q) => { try { return E.check(q).ok === true; } catch { return false; } }; let wrong = 0; const say = (...a) => { wrong++; console.log('LESSON', ...a); };
  for (const l of L) { if (l.tell.length !== 3 || l.tell.filter((t) => t[3]).length !== 1) say(l.id, 'needs three replies and one right one'); for (const t of l.tell) if (!hold(t[1])) say(l.id, 'does not follow:', t[1]); const bad = l.page.filter((p) => !hold(p[1])); if (bad.length !== 1) say(l.id, bad.length, 'wrong lines'); else if (!hold(bad[0][1].split('=')[0] + '= ' + l.fix)) say(l.id, 'the fix does not mend it'); }
  console.log(`${L.length} lessons, ${wrong} faults`); if (wrong) process.exit(1); }
// bodies.html must be its source, letter for letter, plus only what stands between the site's own marks
{ const fs = require('fs'), path = require('path'), r = (f) => fs.readFileSync(path.join(__dirname, f), 'utf8'), same = r('../bodies.html').replace(/<!--site-->[\s\S]*?<!--\/site-->/g, '') === r('bodies.src.html'); console.log('bodies.html carries its page unchanged:', same); if (!same) process.exit(1); }
