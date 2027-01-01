// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// node tools/lean.js   writes lean.html and results/lean/README.md from results/lean/lemmas.json
const fs = require('fs'), path = require('path'), { bar, head, foot, SITE, to } = require('./make.js'), root = path.join(__dirname, '..'), D = JSON.parse(fs.readFileSync(path.join(root, 'results/lean/lemmas.json'), 'utf8')), LEAN = require('../assets/lean.js');
const num = (v) => v.toLocaleString('en-US'), of = (r) => D.lemmas.filter((l) => D.files[l[2]][4] === r), n = num(D.lemmas.length), df = num(of('df').length + of('b9').length), DF = D.files.filter((f) => f[4] === 'df'), ctl = of('df').filter((l) => /\.(mf|ctl|ctrl)_/.test(l[0])).length,
  REC = { df: ['the book’s Lean record', '24950426'], b9: ['the book’s code record', '24817918'], f3: ['the record on matrices whose squares pass', '24761069'], rocket: ['the landing-box record', '24760949'], propcert: ['the throttle record', '24760790'], zhu: ['our file on the 2018 conjecture', ''] }, up = LEAN.n.length - 1, GIT = 'https://github.com/LoiaLabsLLC/LoiaLabsLLC.github.io/blob/main/results/lean/';
const MORE = [['The book, Parts IX and X', `${df} lemmas`, to('24950426'), 'results.html#cube'], ['Seven throttle curves', `${of('propcert').length} more, 7 shared with the landing boxes`, to('24760790'), 'results.html#throttle'], ['Matrices whose squares pass', `${of('f3').length} theorems`, to('24761069'), 'results.html#square'], ['Landing boxes', `${of('rocket').length} theorems`, to('24760949'), 'results.html#edges'], ['A 2018 conjecture, broken', `${of('zhu').length} theorems`, 'results/lean/Paper2Hankel.lean', 'results.html#zhu'], ['Sums over binomials', '10 theorems, not in the list: their log isn’t posted', to('24409917'), to('24409973')]];
fs.writeFileSync(path.join(root, 'lean.html'), head(`${n} lemmas in Lean`, `Every lemma and theorem Lean has passed for Loia Labs, ${df} of them from our book, Certified Algebra: Exact Checks. Search all ${n}, read one, or see what falls if you pull it out.`, `A searchable list of ${n} lemmas and theorems checked in the Lean 4 proof assistant, most of them from the book Certified Algebra: Exact Checks. Each shows its exact statement, the axioms it rests on and the public log that records it. Includes what is not in Lean.`) + `<style>
.bar{position:absolute}body{--bg:#1c0a4d;--ink:#fff}.page{padding-bottom:30px}.page h1{font-size:clamp(48px,13vw,120px);max-width:11ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}.page .lead{max-width:48ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}
.find{padding:0 max(5vw,16px) clamp(44px,7vw,80px)}.find>*{max-width:1180px;margin-inline:auto}#f{display:grid;grid-template-columns:1fr auto;gap:10px}#q{height:60px;width:100%;min-width:0;border:0;border-radius:16px;padding:0 18px;font:700 18px var(--text);background:#fff;color:#150d1d}#f button{min-height:60px;border-radius:16px;background:#ffb454;color:#150d1d;padding:0 20px}#n{font-weight:700;margin-top:16px}
#list{list-style:none;padding:0;margin-top:14px;display:grid;gap:10px}#list li{background:#2c1670;border-radius:14px;padding:15px 17px}#list b{color:#ffb454;overflow-wrap:anywhere}#list code{display:block;font:500 15px/1.5 ui-monospace,"DejaVu Sans Mono",Menlo,Consolas,monospace;overflow-wrap:anywhere;margin-top:7px;white-space:pre-wrap}#list small{display:block;margin-top:9px;font-size:14px;line-height:1.45;color:#c9bcd6}#more{margin-top:14px;min-height:50px}
section.b{padding:clamp(44px,7vw,92px) max(5vw,16px);background:var(--bg);color:var(--ink)}section.b>*{max-width:1180px;margin-inline:auto}section.b h2{font-size:clamp(34px,8vw,72px);max-width:17ch;margin-inline:max(0px,calc((100% - 1180px)/2)) auto}.intro{font-size:18px;max-width:58ch;margin:14px max(0px,calc((100% - 1180px)/2)) 0!important}pre{background:#05070c;color:#ffe3ad;padding:18px;border-radius:12px;white-space:pre-wrap;overflow-wrap:anywhere;font:500 16px/1.5 ui-monospace,"DejaVu Sans Mono",Menlo,Consolas,monospace;margin-top:20px!important}.go2{display:flex;flex-wrap:wrap;gap:10px;margin-top:24px!important}.go2 .btn{min-height:52px;font-size:17px;padding:0 20px}
table{width:100%;border-collapse:collapse;margin-top:22px!important}td{padding:13px 12px 13px 0;border-top:3px solid var(--ink);vertical-align:top;font-size:17px}td:last-child{padding-right:0}td a{font-weight:700}.foot{margin-top:0}</style></head><body>
${bar('lean')}
<main><div class="page two"><h1>${n} lemmas. Lean passed every one.</h1><p class="lead">${df} of them come from our book, Certified Algebra: Exact Checks, where Lean goes through the last two parts step by step. The rest come from four of our papers. Lean is a program that checks a proof line by line and can’t be talked round.</p><figure class="rig" id="rig"><canvas></canvas><figcaption>${n} lights, one for each lemma. Turn it, and tap a light to read that lemma.</figcaption></figure></div>
<div class="find"><form id="f"><input id="q" type="search" autocomplete="off" autocapitalize="off" spellcheck="false" aria-label="Search the lemmas" placeholder="Search: cornerLR, 3 / 100"><button type="button" id="any">Any one</button></form><p id="n" role="status">Loading the list.</p><ol id="list"></ol><button id="more" class="btn" hidden>Show more</button></div>
<section class="b" style="--bg:#ffb454;--ink:#150d1d"><h2>How to read one</h2><pre><code>theorem inc12x (j : ℕ) (hj : 398 ≤ j) :
  rx12 (j + 1) - rx12 j ≤ 3 / 100</code></pre><p class="intro">Take any whole number j from 398 up. This ratio climbs by at most 3/100 when you go to the next j. That’s one claim about endlessly many numbers, and Lean has passed the proof of it.</p><div class="go2"><a class="btn" href="index.html#lean">Pull one out and see what falls</a></div></section>
<section class="b" style="--bg:#3a00ff;--ink:#fff"><h2>What the book’s ${df} add up to</h2><p class="intro"><b>One pattern of 63 always gives first</b>, at every size. And <b>we know how far you can turn it</b> before it does. Lean checked the steps that cover all the large sizes at once. Part IX’s ${of('b9').length} are the groundwork under them: tables with no negative 2 by 2 minor, and moments as sums over paths.</p><p class="intro"><b>What’s not in Lean.</b> The smaller sizes were settled one at a time by exact runs. Two arguments for the second theorem are pencil proofs. And Lean checks the statement as it’s written in the file: that it says what the paper says is a thing people have to read. No outside mathematician has done that yet.</p><div class="go2"><a class="btn" href="${to('24950484')}">Which step is checked where</a><a class="btn two" href="${to('24517068')}">First theorem</a><a class="btn two" href="${to('24423913')}">Second theorem</a><a class="btn two" href="${to('24817879')}">The book</a></div></section>
<section class="b" style="--bg:#f3efe4;--ink:#111"><h2>Run them yourself</h2><p class="intro">Part X’s ${DF.length} Lean files and their logs are in one public record. Part IX’s four files are on our GitHub, with their logs in the book’s code record. Each paper carries its own. Every log ends each theorem with the rules it rests on, and they’re the three that any Mathlib proof may use. ${ctl} of the lemmas are controls and tests that must fail, so the method has a way to say no. The four Part IX files ran on Lean 4.36 and haven’t been run again on a newer version.</p><div class="go2"><a class="btn" href="${to('24950426')}">Files and logs on Zenodo</a><a class="btn two" href="${GIT.replace('/blob/', '/tree/').slice(0, -1)}">The Lean folder on GitHub</a></div>
<table><tbody>${MORE.map(([t, c, f, p]) => `<tr><td><a href="${p}">${t}</a></td><td>${c}</td><td><a href="${f}"${f.startsWith('results') ? ' download' : ''}>Lean</a></td></tr>`).join('')}</tbody></table></section></main>
${foot}
<script src="assets/lean.js"></script><script src="assets/machines.js"></script>
<script>
{ const REC=${JSON.stringify(Object.fromEntries(Object.entries(REC).map(([k, v]) => [k, v[0]])))},$=q=>document.querySelector(q),AX=['propext','Classical.choice','Quot.sound'],at=new Map(LEAN.n.map((x,i)=>[x,i])),top=LEAN.n.length-1;let D=null,hit=[],shown=0;
const falls=i=>{const d=new Set([i]);for(let k=i+1;k<=top;k++)if(LEAN.p[k].some(j=>d.has(j)))d.add(k);return d.size-1};
const row=([n,s,f,a])=>{const li=document.createElement('li'),b=document.createElement('b'),c=document.createElement('code'),m=document.createElement('small'),i=at.get(n),F=D.files[f];b.textContent=n;c.textContent=s;const ax=AX.filter((_,k)=>a>>k&1);m.textContent=(i===top?'This is the theorem in the middle of the picture. '+top+' lemmas hold it up. ':i>=0?'Pull it and '+falls(i)+' fall, the theorem at the top among them. ':'')+(ax.length?'Rests on '+ax.join(', ')+'.':'Rests on no axioms at all.')+' From '+REC[F[4]]+'. File '+F[0]+(F[2]?', log '+F[2]+'.':'. Run it yourself on Lean’s own site.');li.append(b,c,m);return li};
const more=()=>{$('#list').append(...hit.slice(shown,shown+=30).map(row));$('#more').hidden=shown>=hit.length},show=(L,t)=>{hit=L;shown=0;$('#list').textContent='';more();$('#n').textContent=t};
const go=()=>{if(!D)return;const w=$('#q').value.trim().toLowerCase();if(!w)return show(D.lemmas,D.lemmas.length.toLocaleString('en-US')+' of them, in order of name.');const s=w.replace(/\\s+/g,' '),L=D.lemmas.filter(l=>l[0].toLowerCase().includes(s)||l[1].toLowerCase().includes(s));show(L,L.length?L.length.toLocaleString('en-US')+(L.length===1?' lemma':' lemmas')+' with that in it.':'Nothing with that in it. Try a name like cornerLR, or a piece of a formula.')};
const towers=()=>{const COL={df:['#ffb020','#ff3d7f','#ffe03a','#ff6a1f','#c46bff'],b9:['#ff3b5c'],f3:['#37e6c0'],rocket:['#5fc8ff'],propcert:['#c6ff00'],zhu:['#ff5fb0']},R=Object.keys(COL),O=D.lemmas.map((l,i)=>i).sort((a,b)=>{const f=D.lemmas[a][2],h=D.lemmas[b][2];return R.indexOf(D.files[f][4])-R.indexOf(D.files[h][4])||f-h||a-b}),F=[...new Set(O.map(i=>D.lemmas[i][2]))];MACHINES.world($('#rig'),O.map(i=>{const l=D.lemmas[i],c=COL[D.files[l[2]][4]];return{t:l[0]+', in '+D.files[l[2]][0]+'.',c:c[F.indexOf(l[2])%c.length]}}),k=>{$('#q').value='';show([D.lemmas[O[k]]],'The one you tapped.')})};
$('#f').onsubmit=e=>{e.preventDefault();go()};$('#q').oninput=go;$('#more').onclick=more;$('#any').onclick=()=>{if(D){$('#q').value='';show([D.lemmas[Math.floor(Math.random()*D.lemmas.length)]],'One of '+D.lemmas.length.toLocaleString('en-US')+'.')}};
fetch('results/lean/lemmas.json').then(r=>{if(!r.ok)throw 0;return r.json()}).then(d=>{D=d;const h=decodeURIComponent(location.hash.slice(1));if(h)$('#q').value=h;go();towers()}).catch(()=>{$('#n').innerHTML='The list didn’t load. It’s also <a href="results/lean/lemmas.json">here as a file</a>.'}) }
</script></body></html>
`);
fs.writeFileSync(path.join(root, 'results/lean/README.md'), `# Lean

${n} lemmas and theorems that Lean 4 has passed. ${df} are from the book Certified Algebra: Exact Checks from Pencil to AI, Parts IX and X, where they carry the cube theorem and the corner threshold. The rest come from four more records. To search them: [loialabs.com/lean.html](${SITE}lean.html).

| File | What it is |
|---|---|
| [lemmas.json](lemmas.json) | All ${n}: name, exact statement, the file it is in and the axioms its log prints |
| [LRI.lean](LRI.lean) | ${D.files.find((f) => f[0] === 'LRI.lean')[3].toLocaleString('en-US')} of them in one file, ending in \`LRT.cornerLR\`: the corner check of the cube theorem for every size from 401 up. SHA-256 begins \`a7182d04f288a175\` |
| [what_falls.py](what_falls.py) | Reads LRI.lean, finds the ${up} lemmas that hold \`LRT.cornerLR\` up, and says what falls when one is pulled |
| [part9/](part9/) | The four Lean files of the book’s Part IX, ${of('b9').length} lemmas: P3Algebra (the finite algebra of Chapter 48), P3TP2 (two tables with no negative 2 by 2 minor have a product with none), P3Cut (every moment is a sum over paths cut in the middle), P3T1 (the one chain that fails at a single place). They ran on Lean 4.36.0-rc2 with Mathlib 9d581dff and have not been run again on a newer version |
| [Paper2Hankel.lean](Paper2Hankel.lean) ([run it](https://live.lean-lang.org/#url=https%3A%2F%2Floialabs.com%2Fresults%2Flean%2FPaper2Hankel.lean)) | Our check of the counterexample to Zhu's 2018 conjecture, six printed theorems. The credit for the counterexample is shared between Loia Labs and Cinna Davis's [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-jacobi-stirling/README.md) |

\`\`\`
python3 what_falls.py LRF.face_up
\`\`\`

## Every file and log

Part X’s ${DF.length} Lean files with their logs are in the public record [doi:10.5281/zenodo.24950427](https://doi.org/10.5281/zenodo.24950427). The logs of the four Part IX files are in the book’s code record, [doi:10.5281/zenodo.24900915](https://doi.org/10.5281/zenodo.24900915), folder lean_record. A file often carries an earlier one whole, so those counts overlap. The ${n} counts each name once. For the other records the count is the theorems listed from that file.

| Lean file | Theorems | Log | Log fingerprint | Record |
|---|---|---|---|---|
${D.files.map((f) => `| ${f[0]} | ${num(f[3])} | ${f[1]} | ${f[2] ? `\`${f[2]}\`` : ''} | ${REC[f[4]][1] ? `[${REC[f[4]][0]}](${to(REC[f[4]][1])})` : REC[f[4]][0]} |`).join('\n')}

Every theorem in these logs rests on \`propext\`, \`Classical.choice\` and \`Quot.sound\`, or on fewer. Fingerprints are the first 16 hex digits of SHA-256.

## What is not in Lean

Sizes up to 400 for the cube theorem, and up to 2,003 for parts of the threshold, were settled by exact runs. Two arguments for the threshold are pencil proofs. Which step is checked where: [the closing record](${to('24950484')}). Whether a Lean statement says what the paper says has to be read by a person, and no outside mathematician has done that yet.

## Our other Lean records

${MORE.slice(1).map(([t, c, f]) => `- [${t}](${f.startsWith('results/lean/') ? f.slice(13) : f}): ${c}`).join('\n')}

## Credit

The work was directed by the author. Most of the computational work was done with Claude (Anthropic) and Gemini (Google), with support from Grok (xAI). The text was drafted with AI assistance from the project's records and edited by the author, who takes responsibility for its contents.

Made by Loia Labs LLC. MIT licence.
`);
console.log('lean.html', n, 'lemmas,', D.files.length, 'files,', up, 'under the theorem,', ctl, 'controls');
