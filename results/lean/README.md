# Lean

5,400 lemmas and theorems that Lean 4 has passed. 5,297 are from the book Certified Algebra: Exact Checks from Pencil to AI, Parts IX and X, where they carry the cube theorem and the corner threshold. The rest come from four more records. To search them: [loialabs.com/lean.html](https://loialabs.com/lean.html).

| File | What it is |
|---|---|
| [lemmas.json](lemmas.json) | All 5,400: name, exact statement, the file it is in and the axioms its log prints |
| [LRI.lean](LRI.lean) | 1,168 of them in one file, ending in `LRT.cornerLR`: the corner check of the cube theorem for every size from 401 up. SHA-256 begins `a7182d04f288a175` |
| [what_falls.py](what_falls.py) | Reads LRI.lean, finds the 564 lemmas that hold `LRT.cornerLR` up, and says what falls when one is pulled |
| [part9/](part9/) | The four Lean files of the book’s Part IX, 141 lemmas: P3Algebra (the finite algebra of Chapter 48), P3TP2 (two tables with no negative 2 by 2 minor have a product with none), P3Cut (every moment is a sum over paths cut in the middle), P3T1 (the one chain that fails at a single place). They ran on Lean 4.36.0-rc2 with Mathlib 9d581dff and have not been run again on a newer version |
| [Paper2Hankel.lean](Paper2Hankel.lean) ([run it](https://live.lean-lang.org/#url=https%3A%2F%2Floialabs.com%2Fresults%2Flean%2FPaper2Hankel.lean)) | Our check of the counterexample to Zhu's 2018 conjecture, six printed theorems. The credit for the counterexample is shared between Loia Labs and Cinna Davis's [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-jacobi-stirling/README.md) |

```
python3 what_falls.py LRF.face_up
```

## Every file and log

Part X’s 51 Lean files with their logs are in the public record [doi:10.5281/zenodo.24950427](https://doi.org/10.5281/zenodo.24950427). The logs of the four Part IX files are in the book’s code record, [doi:10.5281/zenodo.24900915](https://doi.org/10.5281/zenodo.24900915), folder lean_record. A file often carries an earlier one whole, so those counts overlap. The 5,400 counts each name once. For the other records the count is the theorems listed from that file.

| Lean file | Theorems | Log | Log fingerprint | Record |
|---|---|---|---|---|
| WIRECH.lean | 821 | WIRECH_D84b_r2_log.txt | `23161e8f9596839a` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WIRE5CH.lean | 823 | WIRE5CH_D84c_r2_log.txt | `721e8d94cf618eb7` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WIRE6CH.lean | 874 | WIRE6CH_D86b_log.txt | `5cbaaf1fcac61575` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| V1TS.lean | 36 | V1TS_log.txt | `c3784acd67bc15e5` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P11I4.lean | 213 | P11I4_log.txt | `e3591e7e6463745a` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P18MS4.lean | 997 | P18MS4_log.txt | `1d0628cc10fac416` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P18MS4b2.lean | 1,305 | P18MS4b2_log.txt | `afda249baf9d54b1` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P18MS4b3.lean | 1,305 | P18MS4b3_log.txt | `ca1a34cec16bedd9` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P19MSN.lean | 926 | P19MSN_log.txt | `d6946861afc28480` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P20MSA.lean | 855 | P20MSA_p11c2_log.txt | `b54f23eaa2651d62` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| ST2MS.lean | 102 | ST2MS_log.txt | `01183f630df37694` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| MSR_N.lean | 976 | MSR_N_D88r2_log.txt | `c3da96abc5158a0c` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| MSR_A.lean | 1,065 | MSR_A_D88r2_log.txt | `2edb6e043b53fabd` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| MSR_B.lean | 1,363 | MSR_B_D88r2_log.txt | `d08ab2541b121ecf` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| MSR_C.lean | 1,344 | MSR_C_D88r2_log.txt | `72660b09abdba38c` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| MSR_S.lean | 879 | MSR_S_D88r2_log.txt | `d101be0bbb512daa` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMSQ.lean | 174 | WMSQ_D87_log.txt | `919e08b8dc0579ea` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMS_A.lean | 1,032 | WMS_A_D87_log.txt | `8ddd6554f1101f7e` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMS_N.lean | 954 | WMS_N_D87_log.txt | `2146ca5dc9d6e33a` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMS_B.lean | 1,368 | WMS_B_D87_log.txt | `a296c18a32b4f0fe` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMS_C.lean | 1,368 | WMS_C_D87_log.txt | `ff088bdbe7313ae6` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WMS_S.lean | 869 | WMS_S_D87_log.txt | `a550b44b5c92d019` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRT.lean | 1,606 | LRT_D96_log.txt | `49a60cdc6d60262b` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRP.lean | 79 | LRP_D90_log.txt | `8e67e29a46e7b51f` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRA.lean | 7 | LRA_D91_log.txt | `1e14e2903be36cd7` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRS.lean | 797 | LRS_D92_log.txt | `93a933ae5bfd8dcd` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRF.lean | 1,348 | LRF_D93b_log.txt | `e7d0870522305795` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P3Final.lean | 493 | P3Final_log.txt | `3c41bbab14ade217` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| V2T2.lean | 39 | V2T2_log.txt | `c8a411b9b978b113` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| V2bP2.lean | 116 | V2bP2_log.txt | `3fd4983eb0ca276e` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| V3TA.lean | 171 | V3TA_log.txt | `20044e628c9286d8` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| V4SM.lean | 185 | V4SM_log.txt | `a0c67e685ef82508` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P21CMTa.lean | 623 | P21CMTa_log.txt | `18db2eff371755fb` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| P22CMTb.lean | 779 | P22CMTb_log.txt | `638a952ac77a3671` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF1CH.lean | 352 | CF1CH_D70_log.txt | `2c0a6df8819290fd` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF2CH.lean | 455 | CF2CH_D71_log.txt | `556913dcf53a0600` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF2BCH.lean | 529 | CF2BCH_D72_log.txt | `0bd29ddcca40cebc` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF3ACH.lean | 544 | CF3ACH_D73_log.txt | `a2a2b18c4d13e60d` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF3BCH.lean | 586 | CF3BCH_D74b_log.txt | `463b879b12c6d166` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF3CCH.lean | 621 | CF3CCH_D75_log.txt | `6c95a36ea0188dca` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF3DCH.lean | 632 | CF3DCH_D76_log.txt | `9a0241683300b178` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF4ACH.lean | 672 | CF4ACH_D77_log.txt | `94592514b1ee6ce7` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF4BCH.lean | 698 | CF4BCH_D78_log.txt | `32dde97ae2acfc4f` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF4CCH.lean | 726 | CF4CCH_D79r2_log.txt | `2f1b5135bc373e00` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF4DCH.lean | 741 | CF4DCH_D80r3_log.txt | `4a7cb75bf98cf491` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF5ACH.lean | 756 | CF5ACH_D81r2_log.txt | `04e1dd36295b698c` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF5BCH.lean | 767 | CF5BCH_D82r2_log.txt | `69900755d4c32b2c` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| CF5CCH.lean | 774 | CF5CCH_D83r2_log.txt | `10d33b9c14c2566f` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WIREQ.lean | 39 | WIREQ_D84a_r2_log.txt | `3ae3a636907518f4` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| WIRE6Q.lean | 41 | WIRE6Q_D86a_log.txt | `673d3b4f9f0f4fb4` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| LRI.lean | 1,168 | LRI_log_r2.txt | `12e817eff0385965` | [the book’s Lean record](https://zenodo.org/records/24950427) |
| AsymmetricCDHLayer1.lean | 8 | Asymmetric_CDH_Layer1_v2_desktop_log.txt | `1341bbd1ee705217` | [the record on matrices whose squares pass](https://zenodo.org/records/24761070) |
| EventualTP2Layer.lean | 16 | F3_reader_recompile_log.txt | `f6d68e344a4af232` | [the record on matrices whose squares pass](https://zenodo.org/records/24761070) |
| F3DerivBridge.lean | 6 | F3_reader_recompile_log.txt | `f6d68e344a4af232` | [the record on matrices whose squares pass](https://zenodo.org/records/24761070) |
| F3EventualTP2.lean | 7 | F3_reader_recompile_log.txt | `f6d68e344a4af232` | [the record on matrices whose squares pass](https://zenodo.org/records/24761070) |
| Rocket2DCertificate.lean | 5 | Rocket_reader_recompile_log.txt | `bfd7cfe032067c51` | [the landing-box record](https://zenodo.org/records/24760950) |
| RocketExpBridge.lean | 3 | Rocket_reader_recompile_log.txt | `bfd7cfe032067c51` | [the landing-box record](https://zenodo.org/records/24760950) |
| RocketExpBridgeV2.lean | 7 | Rocket_Stage2AB_v2_desktop_log.txt | `d8e07f16c95e0c90` | [the landing-box record](https://zenodo.org/records/24760950) |
| RocketNonlinearSubdiv.lean | 7 | Rocket_Stage2AB_v2_desktop_log.txt | `d8e07f16c95e0c90` | [the landing-box record](https://zenodo.org/records/24760950) |
| PropCert_DeepBurnHybridIsp.lean | 6 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_DualBellTransitionFail_Refutation.lean | 4 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_DualBellTransitionTight.lean | 6 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_VtvlBucketInteriorFail_Refutation.lean | 4 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_VtvlBucketSafe.lean | 6 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_VtvlLandingIspMdry.lean | 6 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| PropCert_VtvlTightDepth2.lean | 6 | PropCert_Phase3_v2_desktop_log.txt | `cb720fa89eacb78a` | [the throttle record](https://zenodo.org/records/24760791) |
| Paper2Hankel.lean | 6 | run on live.lean-lang.org |  | our file on the 2018 conjecture |
| P3Algebra.lean | 42 | P3Algebra_log.txt | `7b2d82339c300141` | [the book’s code record](https://zenodo.org/records/24900915) |
| P3TP2.lean | 12 | P3TP2_log.txt | `5a8fc86393a81a5b` | [the book’s code record](https://zenodo.org/records/24900915) |
| P3Cut.lean | 51 | P3Cut_log.txt | `e4a6c3b9d7bbc8d9` | [the book’s code record](https://zenodo.org/records/24900915) |
| P3T1.lean | 36 | P3T1_log.txt | `14b9340192a3c31e` | [the book’s code record](https://zenodo.org/records/24900915) |

Every theorem in these logs rests on `propext`, `Classical.choice` and `Quot.sound`, or on fewer. Fingerprints are the first 16 hex digits of SHA-256.

## What is not in Lean

Sizes up to 400 for the cube theorem, and up to 2,003 for parts of the threshold, were settled by exact runs. Two arguments for the threshold are pencil proofs. Which step is checked where: [the closing record](https://zenodo.org/records/24950485/files/What_is_checked_in_Lean_4.pdf). Whether a Lean statement says what the paper says has to be read by a person, and no outside mathematician has done that yet.

## Our other Lean records

- [Seven throttle curves](https://zenodo.org/records/24760791): 38 more, 7 shared with the landing boxes
- [Matrices whose squares pass](https://zenodo.org/records/24761070): 37 theorems
- [Landing boxes](https://zenodo.org/records/24760950): 22 theorems
- [A 2018 conjecture, broken](Paper2Hankel.lean): 6 theorems
- [Sums over binomials](https://zenodo.org/records/24409918): 10 theorems, not in the list: their log isn’t posted

## Credit

The work was directed by the author. Most of the computational work was done with Claude (Anthropic) and Gemini (Google), with support from Grok (xAI). The text was drafted with AI assistance from the project's records and edited by the author, who takes responsibility for its contents.

Made by Loia Labs LLC. MIT licence.
