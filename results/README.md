# Twelve results you can check

From [Loia Labs](https://loialabs.com/). Each one says who has checked it and what that leaves out. The same list with the playable versions is at [loialabs.com/results.html](https://loialabs.com/results.html).

## Checked from outside

### A conjecture from 2018, broken

It said a family of determinants, built on the Jacobi–Stirling triangle, can never drop below zero. Nine numbers in, one of them comes to −7/250.

- **Who has checked it:** The credit is shared between Loia Labs and Cinna Davis’s Solved Conjectures project, which posted the same counterexample six minutes before our paper went up. Each now cites the other. Lean has passed it twice, once from each side. The mathematician who keeps the list of open problems checked it and marked it disproved. The French site Progresser en maths ran the Solved Conjectures proof again and wrote one of its own for any four weights.
- **What that leaves out:** That one value below zero ends the conjecture is read from its definition, by hand. Our rule for tables of every size was tried from outside on 60 random cases and held, but nobody outside has checked its proof.
- [Play it](https://loialabs.com/#zhu) · [Run it in Lean](https://live.lean-lang.org/#url=https%3A%2F%2Floialabs.com%2Fresults%2Flean%2FPaper2Hankel.lean) · [The paper](https://zenodo.org/records/25562690/files/hankel_column_weights_v2.pdf) · [Our Lean file](lean/Paper2Hankel.lean) · [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-jacobi-stirling/README.md) · [The verdict](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html#:~:text=Generalised%20Jacobi) · [The write-up, in French](https://progresser-en-maths.com/matrice-de-hankel/) · [Code](https://zenodo.org/records/25563222)

## Checked line by line in Lean

### Of 63 patterns, the same one always gives first

Six knobs on a Dumont–Foata polynomial, each full or turned down. Whatever the size, one pattern fails before the rest, so one test answers for all 63.

- **Who has checked it:** It’s proved in our book, Certified Algebra: Exact Checks, and every step that has to hold for all sizes at once is checked in Lean. With the next result, that came to 5,156 small steps.
- **What that leaves out:** The smaller sizes rest on exact computer runs. Nobody outside has checked any of it yet.
- [Play it](https://loialabs.com/#cube) · [The paper](https://zenodo.org/records/24845525/files/cube_v2_2026-12-04.pdf) · [The book](https://zenodo.org/records/24900931/files/Certified_Algebra_Exact_Checks_from_Pencil_to_AI.pdf) · [What Lean checked](https://zenodo.org/records/24950485/files/What_is_checked_in_Lean_4.pdf) · [All 5,400 lemmas](lean.html) · [Lean files and logs](https://zenodo.org/records/24950427)

### And we know how far you can turn it

The breaking point of that one pattern gets smaller with every size. A short formula gives it from size 2,004 up. At size 9,000 it’s off by less than one part in a thousand, and that limit keeps tightening.

- **Who has checked it:** Also from the book. Lean, for the steps that hold at every size. Each one is in the list.
- **What that leaves out:** Sizes up to 2,003 rest on exact runs registered before they were made. Two arguments are pencil proofs nobody outside has checked.
- [The paper](https://zenodo.org/records/24845789/files/thresholds_v2_2026-12-04.pdf) · [The book](https://zenodo.org/records/24900931/files/Certified_Algebra_Exact_Checks_from_Pencil_to_AI.pdf) · [What Lean checked](https://zenodo.org/records/24950485/files/What_is_checked_in_Lean_4.pdf)

### Every edge passes. The middle fails.

A landing box can be safe along all four sides and still break inside. The proof covers every point of the box at once, with no sampling.

- **Who has checked it:** Lean, 22 theorems, including the box whose edges pass and whose centre is at least 2/245 short.
- **What that leaves out:** It’s a check on a simplified landing: no wind, no drag, no sensor noise.
- [Play it](https://loialabs.com/#edges) · [The paper](https://zenodo.org/records/24760979/files/Rocket_Dispersion_Lean4_Paper_v5.pdf) · [Lean files and logs](https://zenodo.org/records/24760950)

### It fails both tests. Its square passes.

A matrix can fail the standard positivity test, by −17/4, and its moments can fail theirs, by −34. Square it or cube it and it passes. That settles every moment from the third on.

- **Who has checked it:** Lean, 37 theorems, over the fractions and without calculus.
- **What that leaves out:** The sharper bounds in the paper need three conditions, and those are proved for one family.
- [The paper](https://zenodo.org/records/24761105/files/F3_EventualTP2_Lean4_Paper_v7.pdf) · [Lean files and logs](https://zenodo.org/records/24761070)

### Safe at every point, or broken at one

Seven throttle curves. Five are proved to stay inside their limits everywhere. Two are broken by a single exact point, and one of those passes on all four edges.

- **Who has checked it:** Lean checked all seven.
- **What that leaves out:** The curves are made up, so this says nothing about a real engine. The C version is tested, not proved.
- [The paper](https://zenodo.org/records/24760867/files/PropCert_Paper_v1.pdf) · [Lean files and code](https://zenodo.org/records/24760791)

## Proved by us. Waiting for somebody to try.

### Six knobs. Turn any one up and it falls.

Take the six-variable Dumont–Foata polynomials and divide each by the square of the one before. On the cube from 1/2 to 1, raising any of the six variables lowers that ratio, at every size from 3 up.

- **Who has checked it:** Exact certificates for sizes 3 to 52, with 21 to 51 run again on a second machine. Beyond that, two written proofs: one by analysis, and one with no calculus that passed a test sealed before it ran, after a first attempt failed and was kept.
- **What that leaves out:** No outside expert has reviewed the proofs yet, and this one isn’t in Lean.
- [Play it](https://loialabs.com/#six) · [The paper](https://zenodo.org/records/24900864/files/Six_Variable_Dumont_Foata_v7.pdf) · [The second machine](https://zenodo.org/records/23891158)

### Try any number. Only 1 survives.

Cube each row of Pascal’s triangle, weight it by x and add it up. At 1 the list passes every test. Any other x above zero breaks it.

- **Who has checked it:** Two separate programs checked the recurrence the proof starts from. The columns you play with are run again by the script below.
- **What that leaves out:** No outside mathematician has read the proof. The paper says which two steps to go after first.
- [Play it](https://loialabs.com/#cubes) · [The paper](https://zenodo.org/records/24455422/files/franel.pdf) · [Check it](check_results.py)

### Between 0 and 1, only 1/4 survives

Put an x inside Apéry’s numbers. They pass at 0, at 1/4 and from 1 up. Everywhere else above zero, they break.

- **Who has checked it:** Exact runs, and a proof written out in full. Solved Conjectures later proved the same full answer its own way, not having found ours, and now cites our paper as the earlier one. There is a stricter test, where the shifted tables must pass too. Two groups settled that before us: Knowledge Sense from 1 up, Brandon Li and Ethan Yeroushalmi between 0 and 1.
- **What that leaves out:** No outside mathematician has read our proof.
- [Play it](https://loialabs.com/#quarter) · [The paper](https://zenodo.org/records/24423600/files/apery_classification_v2_98730236d807f67a.pdf) · [Code](https://zenodo.org/records/24331682) · [Check it](check_results.py) · [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sokal-apery-moment-threshold/HAMBURGER.md) · [Li and Yeroushalmi](https://doi.org/10.5281/zenodo.24043854)

### A 4-bit multiplier takes 121 terms. Not 120.

Built the two-level way, a circuit that multiplies two 4-bit numbers needs 121 product terms. The proof is a list of weights that add up to 241/2, and terms come whole. The first S-box of the DES cipher takes 52, by 103/2.

- **Who has checked it:** The paper’s own checker, and a second script that shares no code with it and has no solver in it. It rebuilds the multiplier, tries all 606 candidate terms, checks our 121-term circuit, and refuses the proof if one weight is raised.
- **What that leaves out:** No outside expert has read it. It counts two-level circuits only. Chips use more levels, and fewer parts.
- [Play it](https://loialabs.com/#half) · [The paper](https://zenodo.org/records/24540315/files/Certified_Boolean_Synthesis_and_Hardware_Verification_v4%20%281%29.pdf) · [Check it](check_boolean.py)

### 221 pieces. Not one fewer.

The table at the heart of AES encryption, built the two-level way, takes 221 product terms. We had a circuit with 221. This proves nobody will find one with 220.

- **Who has checked it:** A short script rebuilds the table from its definition and checks the proof in seconds. No solver has to be trusted.
- **What that leaves out:** No outside expert has read it. It’s about the size of the circuit, and it doesn’t weaken AES.
- [Play it](https://loialabs.com/#aes) · [The paper](https://zenodo.org/records/24657129/files/The%20AES%20S-box%20Needs%20Exactly%20221%20Product%20Terms%20A%20Proof%20Checked%20Without%20a%20Solver.pdf) · [The circuit and the script](https://zenodo.org/records/24654976)

### Use a one-time key twice: 1 in 337,225

A Winternitz key is good for one message. Use it twice, at the size inside SLH-DSA-128, and the chance that a random third message can be forged is 2.965378341180 in a million, certified to twelve figures. The formula people use comes out about 11% too high. The average hides a split: the typical reuse leaves 29 bits, but 1 in 100 leave 14.3 bits or less. A signer who retries until the checksum is at most 255, 1.38 tries on average, lifts that weakest 1% to 24.2 bits.

- **Who has checked it:** The run was sealed before it started. On small keys it matches a count of every case. We also threw three billion random tries at it: 1 in 329,888, about as close as luck allows. The split and the fix were sealed too: a million reuses each, every one counted exactly.
- **What that leaves out:** No outside expert has read it. It assumes a perfect hash, and the fix needs a signer that can retry.
- [Play it](https://loialabs.com/#reuse) · [The paper](https://zenodo.org/records/25885678/files/Reusing_a_Winternitz_key_v3.pdf) · [Code and logs](https://zenodo.org/records/25885731) · [Three billion tries](one_time_key_tries.js)

## Run it

```
python3 check_results.py
```

Python's standard library only. It works the 2018 determinant out again, then finds the size at which each x on the two playable cards breaks, and checks the small sizes by a second method. Give it a bigger number, such as `python3 check_results.py 40`, to look further.

```
python3 check_boolean.py
```

The 4-bit multiplier and the first DES S-box: it builds each one, lists every candidate term, and checks the weights in `boolean_certs.json` and our circuits against them. No solver.

`lean/Paper2Hankel.lean` is our Lean 4 file for the 2018 conjecture. [Run it on Lean's own website](https://live.lean-lang.org/#url=https%3A%2F%2Floialabs.com%2Fresults%2Flean%2FPaper2Hankel.lean), with nothing to install. It compiled on Lean 4.36.0-rc2 with Mathlib 9d581dff, and again on that site with Lean 4.38.0-rc2: no errors, six theorems printed, and eight notes about style. Its six printed theorems rest on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. SHA-256 begins `d6861dd22bc3a274`. To check it, put it in a Lean 4 project that has Mathlib and run `lake env lean Paper2Hankel.lean`.

## Lean

[lean/](lean/) holds the Lean files we can show in full here, the list of all 5,400 lemmas Lean has passed for us, and a script that pulls one lemma out and says what falls.

## Credit

The credit for the counterexample to the 2018 conjecture is shared between Loia Labs and Cinna Davis's [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-jacobi-stirling/README.md) project, which posted it first, by six minutes, and has a Lean proof of it. We claim no priority.

The work was directed by the author. Most of the computational work was done with Claude (Anthropic) and Gemini (Google), with support from Grok (xAI). The text was drafted with AI assistance from the project's records and edited by the author, who takes responsibility for its contents.

Made by Loia Labs LLC. Code in this folder: MIT. Papers: the licence on each record.
