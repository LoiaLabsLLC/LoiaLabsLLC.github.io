// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// node tools/results.js   writes results.html and results/README.md from the one list below
const fs = require('fs'), path = require('path'), { bar, head, foot, SITE, RECORDS } = require('./make.js'), root = path.join(__dirname, '..');
const LIVE = 'https://live.lean-lang.org/#url=https%3A%2F%2Floialabs.com%2Fresults%2Flean%2FPaper2Hankel.lean', GIT = 'https://github.com/LoiaLabsLLC/LoiaLabsLLC.github.io/blob/main/results/', rec = (id) => { const r = RECORDS.find((q) => q.id === id); if (!r) throw new Error('no record ' + id); return r.u || `https://zenodo.org/records/${id}`; };
// [id, play?, title, what it says, who has checked it, what that leaves out, [[link, address or record]]]
const G = [['Checked from outside', '#ffd23f', '#1d1600', [
  ['zhu', 1, 'A conjecture from 2018, broken', 'It said a family of determinants, built on the Jacobi–Stirling triangle, can never drop below zero. Nine numbers in, one of them comes to −7/250.', 'Shared credit: Cinna Davis of the Solved Conjectures project posted the same counterexample six minutes before our paper went up, and each of us now cites the other. Lean has passed it twice, once from each side. The mathematician who keeps the list of open problems checked it and marked it disproved. The French site Progresser en maths ran the Solved Conjectures proof again and wrote one of its own for any four weights.', 'That one value below zero ends the conjecture is read from its definition, by hand. Our rule for tables of every size was tried from outside on 60 random cases and held, but nobody outside has checked its proof.', [['Run it in Lean', LIVE], ['The paper', '24332238'], ['Our Lean file', GIT + 'lean/Paper2Hankel.lean'], ['Solved Conjectures', 'https://github.com/1337isnot1337/solved-conjectures'], ['The verdict', 'https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html'], ['The write-up, in French', 'https://progresser-en-maths.com/matrice-de-hankel/'], ['Code', '24332211']]]]],
 ['Checked line by line in Lean', '#3a00ff', '#fff', [
  ['cube', 1, 'Of 63 patterns, the same one always gives first', 'Six knobs on a Dumont–Foata polynomial, each full or turned down. Whatever the size, one pattern fails before the rest, so one test answers for all 63.', 'Every step that has to hold for all sizes at once is checked in Lean. With the next result, that came to 5,156 small steps.', 'The smaller sizes rest on exact computer runs. Nobody outside has checked any of it yet.', [['The paper', '24517068'], ['What Lean checked', '24950484'], ['All 5,259 lemmas', 'lean.html'], ['Lean files and logs', '24950426']]],
  ['value', 0, 'And we know how far you can turn it', 'The breaking point of that one pattern gets smaller with every size. A short formula gives it from size 2,004 up. At size 9,000 it’s off by less than one part in a thousand, and that limit keeps tightening.', 'Lean, for the steps that hold at every size. Each one is in the list.', 'Sizes up to 2,003 rest on exact runs registered before they were made. Two arguments are pencil proofs nobody outside has checked.', [['The paper', '24423913'], ['What Lean checked', '24950484']]],
  ['edges', 1, 'Every edge passes. The middle fails.', 'A landing box can be safe along all four sides and still break inside. The proof covers every point of the box at once, with no sampling.', 'Lean, 22 theorems, including the box whose edges pass and whose centre is at least 2/245 short.', 'It’s a check on a simplified landing: no wind, no drag, no sensor noise.', [['The paper', '24760978'], ['Lean files and logs', '24760949']]],
  ['square', 0, 'It fails both tests. Its square passes.', 'A matrix can fail the standard positivity test, by −17/4, and its moments can fail theirs, by −34. Square it or cube it and it passes. That settles every moment from the third on.', 'Lean, 37 theorems, over the fractions and without calculus.', 'The sharper bounds in the paper need three conditions, and those are proved for one family.', [['The paper', '24761104'], ['Lean files and logs', '24761069']]],
  ['throttle', 0, 'Safe at every point, or broken at one', 'Seven throttle curves. Five are proved to stay inside their limits everywhere. Two are broken by a single exact point, and one of those passes on all four edges.', 'Lean checked all seven.', 'The curves are made up, so this says nothing about a real engine. The C version is tested, not proved.', [['The paper', '24760865'], ['Lean files and code', '24760790']]]]],
 ['Proved by us. Waiting for somebody to try.', '#e5122e', '#fff', [
  ['cubes', 1, 'Try any number. Only 1 survives.', 'Cube each row of Pascal’s triangle, weight it by x and add it up. At 1 the list passes every test. Any other x above zero breaks it.', 'Two separate programs checked the recurrence the proof starts from. The columns you play with are run again by the script below.', 'No outside mathematician has read the proof. The paper says which two steps to go after first.', [['The paper', '24455421'], ['Check it', GIT + 'check_results.py']]],
  ['quarter', 1, 'Between 0 and 1, only 1/4 survives', 'Put an x inside Apéry’s numbers. They pass at 0, at 1/4 and from 1 up. Everywhere else above zero, they break.', 'Exact runs, and a proof written out in full. Another group, Knowledge Sense, proved the part from 1 up before we posted ours.', 'No outside mathematician has read our proof.', [['The paper', '24331815'], ['Code', '24331681'], ['Check it', GIT + 'check_results.py']]],
  ['half', 1, 'A 4-bit multiplier takes 121 terms. Not 120.', 'Built the two-level way, a circuit that multiplies two 4-bit numbers needs 121 product terms. The proof is a list of weights that add up to 241/2, and terms come whole. The first S-box of the DES cipher takes 52, by 103/2.', 'The paper’s own checker, and a second script that shares no code with it and has no solver in it. It rebuilds the multiplier, tries all 606 candidate terms, checks our 121-term circuit, and refuses the proof if one weight is raised.', 'No outside expert has read it. It counts two-level circuits only. Chips use more levels, and fewer parts.', [['The paper', '24540314'], ['Check it', GIT + 'check_boolean.py']]],
  ['aes', 0, '221 pieces. Not one fewer.', 'The table at the heart of AES encryption, built the two-level way, takes 221 product terms. We had a circuit with 221. This proves nobody will find one with 220.', 'A short script rebuilds the table from its definition and checks the proof in seconds. No solver has to be trusted.', 'No outside expert has read it. It’s about the size of the circuit, and it doesn’t weaken AES.', [['The paper', '24657128']]]]]];
const all = G.flatMap((g) => g[3]), N = { 8: 'Eight', 9: 'Nine', 10: 'Ten' }[all.length], url = (v) => (/^\d+$/.test(v) ? rec(v) : v), esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
if (require.main === module) {
  fs.writeFileSync(path.join(root, 'results.html'), head('Results you can check', `${N} results from Loia Labs, each with its proof, who has checked it, and what is still open. One was confirmed by an outside mathematician, six are checked in Lean.`, `${N} results in mathematics from Loia Labs. Each has a page to play with or a paper to read, says who has checked it, and says what that check leaves out. Includes a 2018 conjecture disproved and confirmed from outside, and results checked in the Lean 4 proof assistant.`) + `<style>
.bar{position:absolute}body{--bg:#0d3b2e;--ink:#fff}.page{padding-bottom:clamp(40px,6vw,76px)}.page h1{font-size:clamp(48px,13vw,120px);max-width:11ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}.page .lead{max-width:44ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}
section.b{padding:clamp(44px,7vw,92px) max(5vw,16px);background:var(--bg);color:var(--ink)}section.b>*{max-width:1180px;margin-inline:auto}section.b h2{font-size:clamp(34px,8vw,72px);max-width:16ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}
.r{border-top:3px solid var(--ink);padding:26px 0 30px;display:grid;gap:12px 56px;scroll-margin-top:20px}.list{margin-top:26px!important}.r h3{font-size:clamp(30px,7.4vw,50px);max-width:17ch}.r .say{font-size:19px;line-height:1.45;max-width:46ch;margin-top:12px}.r dl{display:grid;gap:10px;margin:0;font-size:16.5px;line-height:1.45;max-width:54ch}.r dt{font-weight:700}.r dd{margin:0}.go{display:flex;flex-wrap:wrap;gap:8px;margin-top:16px}.go .btn{min-height:48px}.go .play{background:var(--ink);color:var(--bg)}.go a:not(.play){background:transparent;color:var(--ink);box-shadow:inset 0 0 0 2px var(--ink)}
@media(min-width:900px){.r{grid-template-columns:minmax(0,1.1fr) minmax(0,1fr);padding:36px 0 40px}.r dl{align-self:center}}
pre{background:#05070c;color:#d9f3ff;padding:18px;border-radius:12px;overflow-x:auto;font:500 15px/1.5 ui-monospace,Menlo,Consolas,monospace;margin-top:20px!important}.intro{font-size:18px;max-width:58ch;margin:14px max(0px,calc((100% - 1180px)/2)) 0!important}.go2{display:flex;flex-wrap:wrap;gap:10px;margin-top:26px!important}.go2 .btn{min-height:54px;font-size:17px;padding:0 22px}.foot{margin-top:0}</style></head><body>
${bar('results')}
<main><div class="page"><h1>${N} results. Try to break one.</h1><p class="lead">Each says what it claims, who has checked it and what’s still open. Play the ones you can play.</p></div>
${G.map(([h, bg, ink, L]) => `<section class="b" style="--bg:${bg};--ink:${ink}"><h2>${h}</h2><div class="list">${L.map(([id, play, t, say, who, not, links]) => `<article class="r" id="${id}"><div><h3>${t}</h3><p class="say">${say}</p><p class="go">${play ? `<a class="btn play" href="index.html#${id}">Play it</a>` : ''}${links.map(([w, v]) => `<a class="btn" href="${esc(url(v))}">${w}</a>`).join('')}</p></div><dl><div><dt>Who has checked it</dt><dd>${who}</dd></div><div><dt>What that leaves out</dt><dd>${not}</dd></div></dl></article>`).join('\n')}</div></section>`).join('\n')}
<section class="b" style="--bg:#f3efe4;--ink:#111"><h2>Run it yourself</h2><p class="intro">This works three of them out again in whole-number fractions. It needs Python and nothing else.</p><pre><code>python3 check_results.py</code></pre><p class="intro">The Lean file holds six printed theorems about the 2018 conjecture. In a Lean 4 project with Mathlib, each one ends by listing what it rests on: <b>propext, Classical.choice, Quot.sound</b>. Those are the three rules any Mathlib proof may use, and there’s no “sorry”, Lean’s word for a gap.</p><p class="intro"><b>Nothing to install:</b> the first button runs our file on Lean’s own website. Give it a minute. Open “All Messages” and you’ll find the six theorems. Yellow notes are about style. An error would be red, and there are none.</p><div class="go2"><a class="btn" href="${LIVE}">Run it in Lean</a><a class="btn two" href="results/check_results.py" download>Get the script</a><a class="btn two" href="results/lean/Paper2Hankel.lean" download>Get the Lean file</a><a class="btn two" href="${GIT.replace('/blob/', '/tree/').slice(0, -1)}">All of it on GitHub</a></div></section>
<section class="b" style="--bg:#0d3b2e;--ink:#fff"><h2>Found a hole?</h2><p class="intro">Tell us. If you’re right, we correct it here and in the paper.</p><div class="go2"><a class="btn" href="mailto:research@loialabs.com?subject=About%20a%20result">research@loialabs.com</a><a class="btn two" href="papers.html">Every paper</a><a class="btn two" href="method.html">How we check</a></div></section></main>
${foot}</body></html>
`);
  const md = (s) => s.replace(/’/g, '’').replace(/\|/g, '\\|');
  fs.writeFileSync(path.join(root, 'results/README.md'), `# ${N} results you can check

From [Loia Labs](${SITE}). Each one says who has checked it and what that leaves out. The same list with the playable versions is at [loialabs.com/results.html](${SITE}results.html).

${G.map(([h, , , L]) => `## ${h}\n\n${L.map(([id, play, t, say, who, not, links]) => `### ${md(t)}\n\n${md(say)}\n\n- **Who has checked it:** ${md(who)}\n- **What that leaves out:** ${md(not)}\n- ${play ? `[Play it](${SITE}#${id}) · ` : ''}${links.map(([w, v]) => `[${w}](${v.startsWith(GIT) ? v.slice(GIT.length) : url(v)})`).join(' · ')}`).join('\n\n')}`).join('\n\n')}

## Run it

\`\`\`
python3 check_results.py
\`\`\`

Python's standard library only. It works the 2018 determinant out again, then finds the size at which each x on the two playable cards breaks, and checks the small sizes by a second method. Give it a bigger number, such as \`python3 check_results.py 40\`, to look further.

\`\`\`
python3 check_boolean.py
\`\`\`

The 4-bit multiplier and the first DES S-box: it builds each one, lists every candidate term, and checks the weights in \`boolean_certs.json\` and our circuits against them. No solver.

\`lean/Paper2Hankel.lean\` is our Lean 4 file for the 2018 conjecture. [Run it on Lean's own website](${LIVE}), with nothing to install. It compiled on Lean 4.36.0-rc2 with Mathlib 9d581dff, and again on that site with Lean 4.38.0-rc2: no errors, six theorems printed, and eight notes about style. Its six printed theorems rest on \`propext\`, \`Classical.choice\` and \`Quot.sound\`, with no \`sorry\`. SHA-256 begins \`d6861dd22bc3a274\`. To check it, put it in a Lean 4 project that has Mathlib and run \`lake env lean Paper2Hankel.lean\`.

## Lean

[lean/](lean/) holds the Lean files we can show in full here, the list of all 5,259 lemmas Lean has passed for us, and a script that pulls one lemma out and says what falls.

## Credit

The counterexample to the 2018 conjecture is shared with Cinna Davis of the [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures) project, who posted it first, by six minutes, and has a Lean proof of it. We claim no priority.

The work was directed by Joshua W. Davis. Most of the computational work was done with Claude (Anthropic) and Gemini (Google), with support from Grok (xAI).

Made by Loia Labs LLC. Code in this folder: MIT. Papers: the licence on each record.
`);
  console.log('results', all.length);
}
module.exports = { G };
