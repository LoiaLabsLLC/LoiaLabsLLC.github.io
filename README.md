# Loia Labs website

The site of Loia Labs LLC, at https://loialabs.com. Plain files: open index.html and it runs. Nothing to install or build.

**Start with the results:** [eleven of them](results/README.md), each with who has checked it and what that leaves out. One was confirmed by an outside mathematician, six are checked in Lean 4, and two short scripts work four of them out again ([one](results/check_results.py), [two](results/check_boolean.py)). The [Lean folder](results/lean/) lists 5,400 lemmas and lets you pull one out to see what falls.

| Page | What it is |
|---|---|
| results.html | The results list, written by `node tools/results.js` together with `results/README.md` |
| lean.html | Every Lean lemma from the book and four papers, searchable. `node tools/lean.js` writes it; the list is `results/lean/lemmas.json` |
| index.html | Thirty-four toys and Lemma, the prover, one a screen, each on a real result. "Show the math" proves the sums again on the reader's own device. |
| index.html, first card | Our first theorem in glass. The sheets in the cube are levels of the ratio R3 = G4 / G3^2 of Dumont-Foata polynomials with the knobs in pairs. `assets/cube.js` traces the cube live in WebGL; `assets/glass-*.webp` is the same scene traced ahead of time, for phones without it, and `assets/plate-*.webp` is that scene without the cube |
| captain.html | The Captain Who Ran: six scenes to play on the Treasure of Lima. After each one, what is on record and what is only told. Its sums are in `assets/pencil.js`, its drawings in `assets/ship.js`, its scenes in `assets/captain.js`; `node tools/captain.js` writes the page |
| bodies.html | Five worlds: what NASA found, what body the sums allow, and where the sums stop. The page itself is `tools/bodies.src.html`, kept exactly as it was made; `node tools/bodies.js` adds the top bar, the share tags and the link to `bodies_hand_math.pdf` |
| check.html | Lemma, the prover: a claim about polynomials in one unknown is proved on a whole stretch or broken at a point, with the steps and a certificate. The prover is `assets/prove.js`, the page's own code is `assets/prover.js`, and `assets/check_certificate.py` checks a certificate without either of them |
| teach.html | Teach Lemma: ten lessons where the reader is the teacher, with worksheets to print |
| light.html | The Light Lab: seven camera tricks for a phone |
| papers.html | The papers: where to start, then all of them by subject, searchable, with the 3D pages and code records. library.html is the old address and sends people on |
| method.html | Certified algebra, the exact checker, the tests, the book |
| contact.html | Work with us, fund us, and Castlink |

## Changing it

- Words on the toys: `tools/make.js`, then `node tools/make.js`
- The front card: `assets/cube.js` (the live glass), `assets/toys.js` under `T.world` (six rings as six switches, 64 settings, and the 64 towers on the horizon, each as tall as its exact ratio). `assets/glass-*.webp`, `plate-*.webp` and `sky.png` are its traced pictures.
- The machine on each inner page: `assets/machines.js`. Papers on a wheel, results as walls that get hit, fractions closing in on the square root of 2, a hunt for one wrong sum, and a world of Lean lemmas.
- Results: `tools/results.js`, then `node tools/results.js`. `node tools/check.js` checks that each one names who has checked it and what is left open, and works out every column of the two skyline toys again.
- Words on the other pages: `tools/pages.js`, then `node tools/pages.js`
- Lemma's lessons: `assets/lessons.js`, then `node tools/check.js`. Each page must hold exactly one wrong line.
- Sums under the toys: `assets/math.js`, then `node tools/check.js`. It fails if one sum is wrong, or if a sum could not fail.
- The library refreshes itself every Monday from the DepositPages list (`tools/refresh.py`).

## Lemma

She has two jobs. On check.html and the home page she settles claims, and her words there are the result. On teach.html she plays a pupil who gets things wrong on purpose.

`assets/lemma.js` draws the face, its peel, the ten electrodes and the beams by sums alone; the face is invented; there is no photo, no real person and no library. Nothing Lemma says is generated. Touch the glass or the neck and she burns a smile into the page, which heals. Put her right and she burns the wrong answers out. "No lasers", calm mode, and a device set to reduce motion all skip the show and keep the result. Enter fires, P peels.

## Privacy

No trackers and no cookies. The camera tools work on the phone itself and send nothing. The browser keeps four notes for the reader alone: calm mode, which toys are finished, Lemma's version, and when each of her lessons was last got right.

## Credit

Made by Loia Labs LLC. Licence: MIT, in LICENSE. The fonts, Anton, DM Sans and Nothing You Could Do, carry their own open licences in assets/fonts.

## Castlink

The Castlink name and logo (`assets/castlink.webp`, `assets/castlink-small.webp`) are not covered by the MIT licence.

## Web address

`SITE` in `tools/make.js` is the one place the address is written. If the domain ever changes, change it there and in `CNAME`, then run `node tools/make.js && node tools/captain.js && node tools/bodies.js && node tools/pages.js && node tools/results.js && node tools/lean.js`.
