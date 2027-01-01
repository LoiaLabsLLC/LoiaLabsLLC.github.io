import Mathlib

/-!
Phase 3, kit 1, file 2 of 2: the finite algebra of Theorem (H) and of the t1t1t1 repair, in Lean 4.
Certificate chat, 24 November 2026. Every statement here was first checked in exact arithmetic in Python
(hankel_tp_exact.py, t1t1t1_repair.py). This file is UNCOMPILED until the desktop run succeeds.
Run (inside the Lean project): lake env lean P3Algebra.lean
Expected: no errors, no `sorry`, and every `#print axioms` line lists only propext, Classical.choice, Quot.sound.
-/

namespace P3

/-! ## Theorem (H), case (A): the closed-form factorization (polynomial identities). -/

/-- alpha_(2h) + alpha_(2h+1) = 2h^2 + (u+v+w-1)h + uv, with alpha_(2h-1) = (h+u-1)(h+v-1), alpha_(2h) = h(h+w-1). -/
theorem caseA_sum (h u v w : ℚ) :
    h * (h + w - 1) + ((h + 1) + u - 1) * ((h + 1) + v - 1) = 2 * h ^ 2 + (u + v + w - 1) * h + u * v := by
  ring

/-- alpha_(2h-1) alpha_(2h) = lambda_h = h(h+u-1)(h+v-1)(h+w-1). -/
theorem caseA_prod (h u v w : ℚ) :
    ((h + u - 1) * (h + v - 1)) * (h * (h + w - 1)) = h * (h + u - 1) * (h + v - 1) * (h + w - 1) := by
  ring

/-- The shift: delta - XY = e - a^2, with X = a+b, Y = a+c, e = delta - (ab+bc+ca). -/
theorem caseA_shift (a b c d : ℚ) : d - (a + b) * (a + c) = (d - (a * b + b * c + c * a)) - a ^ 2 := by
  ring

/-! ## The chain t1t1t1: weights, Stieltjes table, minors of the production matrix. -/

/-- level weights b_k = 2k^2 + (2+3t)k + 3t -/
def b (k t : ℚ) : ℚ := 2 * k ^ 2 + (2 + 3 * t) * k + 3 * t
/-- fall weights lambda_k = k(k+t)^3 -/
def lam (k t : ℚ) : ℚ := k * (k + t) ^ 3
/-- q = lambda_1 - b_0 b_1, minus the corner minor of T -/
def qv (t : ℚ) : ℚ := lam 1 t - b 0 t * b 1 t

/-- The Stieltjes table: S t n k is the weighted path sum from height 0 to height k in n steps. -/
def S (t : ℚ) : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else S t n (k - 1)) + S t n k * b (k : ℚ) t + S t n (k + 1) * lam ((k : ℚ) + 1) t

/-- The production matrix T: b_k on the diagonal, 1 above it, lambda_(k+1) below it. -/
def T (t : ℚ) (i j : ℕ) : ℚ :=
  if i = j then b (i : ℚ) t else if j = i + 1 then 1 else if i = j + 1 then lam (i : ℚ) t else 0

/-- the 2x2 minor of T on rows {i, i'} and columns {j, j'} -/
def minor2 (t : ℚ) (i i' j j' : ℕ) : ℚ := T t i j * T t i' j' - T t i j' * T t i' j

/-- the 2x2 minor of S on rows {2, 3} and columns {k, k'} -/
def s2 (t : ℚ) (k k' : ℕ) : ℚ := S t 2 k * S t 3 k' - S t 2 k' * S t 3 k

/-! ### Column 01 of the compound matrix C2(T): only (01,01) can be negative. -/
theorem c01_01 (t : ℚ) : minor2 t 0 1 0 1 = b 0 t * b 1 t - lam 1 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c01_02 (t : ℚ) : minor2 t 0 2 0 1 = b 0 t * lam 2 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c01_12 (t : ℚ) : minor2 t 1 2 0 1 = lam 1 t * lam 2 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c01_03 (t : ℚ) : minor2 t 0 3 0 1 = 0 := by simp [minor2, T]
theorem c01_13 (t : ℚ) : minor2 t 1 3 0 1 = 0 := by simp [minor2, T]
theorem c01_23 (t : ℚ) : minor2 t 2 3 0 1 = 0 := by simp [minor2, T]

/-! ### Column 12 of C2(T). -/
theorem c12_01 (t : ℚ) : minor2 t 0 1 1 2 = 1 := by simp [minor2, T]
theorem c12_02 (t : ℚ) : minor2 t 0 2 1 2 = b 2 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c12_03 (t : ℚ) : minor2 t 0 3 1 2 = lam 3 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c12_12 (t : ℚ) : minor2 t 1 2 1 2 = b 1 t * b 2 t - lam 2 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c12_13 (t : ℚ) : minor2 t 1 3 1 2 = b 1 t * lam 3 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)
theorem c12_23 (t : ℚ) : minor2 t 2 3 1 2 = lam 2 t * lam 3 t := by
  first | (simp [minor2, T]; done) | (simp [minor2, T]; ring)

/-! ## The induction step (Step 4 of the note), as a statement about numbers.
New s(01) and s(12) after one step, given the old minors s(K) >= 0, the invariant, and (C2)-(C4). -/
theorem induction_step (b0 b1 b2 l1 l2 l3 s01 s02 s03 s12 s13 s23 : ℚ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (h01 : 0 ≤ s01) (h02 : 0 ≤ s02) (h03 : 0 ≤ s03) (h12 : 0 ≤ s12) (h13 : 0 ≤ s13) (h23 : 0 ≤ s23)
    (hC2 : 0 ≤ b1 * b2 - l2)
    (hC3 : (l1 - b0 * b1) * b0 ≤ l1 * b2)
    (hC4 : l1 - b0 * b1 ≤ b1 * b2 - l2)
    (hinv : (l1 - b0 * b1) * s01 ≤ l1 * l2 * s12) :
    0 ≤ -(l1 - b0 * b1) * s01 + b0 * l2 * s02 + l1 * l2 * s12 ∧
    (l1 - b0 * b1) * (-(l1 - b0 * b1) * s01 + b0 * l2 * s02 + l1 * l2 * s12) ≤
      l1 * l2 * (s01 + b2 * s02 + l3 * s03 + (b1 * b2 - l2) * s12 + b1 * l3 * s13 + l2 * l3 * s23) := by
  have hn01 : 0 ≤ -(l1 - b0 * b1) * s01 + b0 * l2 * s02 + l1 * l2 * s12 := by
    nlinarith [mul_nonneg (mul_nonneg hb0 hl2) h02]
  refine ⟨hn01, ?_⟩
  have hL : 0 ≤ l1 * l2 := mul_nonneg hl1 hl2
  have hn12 : 0 ≤ s01 + b2 * s02 + l3 * s03 + (b1 * b2 - l2) * s12 + b1 * l3 * s13 + l2 * l3 * s23 := by
    have := mul_nonneg hb2 h02; have := mul_nonneg hl3 h03; have := mul_nonneg hC2 h12
    have := mul_nonneg (mul_nonneg hb1 hl3) h13; have := mul_nonneg (mul_nonneg hl2 hl3) h23
    linarith
  rcases le_total (l1 - b0 * b1) 0 with hq | hq
  · have h1 : (l1 - b0 * b1) * (-(l1 - b0 * b1) * s01 + b0 * l2 * s02 + l1 * l2 * s12) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hq hn01
    have h2 := mul_nonneg hL hn12
    linarith
  · nlinarith [mul_le_mul_of_nonneg_right hC3 (mul_nonneg hl2 h02),
               mul_le_mul_of_nonneg_right hC4 (mul_nonneg hL h12),
               mul_nonneg (mul_nonneg hq hq) h01,
               mul_nonneg hL h01, mul_nonneg hL (mul_nonneg hl3 h03),
               mul_nonneg hL (mul_nonneg (mul_nonneg hb1 hl3) h13),
               mul_nonneg hL (mul_nonneg (mul_nonneg hl2 hl3) h23)]

/-! ## (C2), (C3), (C4) for t1t1t1 on [0, 1/2]. -/

/-- (C2): b_k b_(k+1) - lambda_(k+1) >= 0 for k = 1 + j, j >= 0 (any real j >= 0, so every k >= 1). -/
theorem C2 (j t : ℚ) (hj : 0 ≤ j) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ b (1 + j) t * b (2 + j) t - lam (2 + j) t := by
  have e : b (1 + j) t * b (2 + j) t - lam (2 + j) t =
      32 + 84 * t + t ^ 2 * (42 - 2 * t) + j * (80 + 126 * t + t ^ 2 * (33 - t)) +
      j ^ 2 * (68 + 60 * t + 6 * t ^ 2) + j ^ 3 * (24 + 9 * t) + 3 * j ^ 4 := by
    unfold b lam; ring
  rw [e]
  have h42 : 0 ≤ 42 - 2 * t := by linarith
  have h33 : 0 ≤ 33 - t := by linarith
  nlinarith [mul_nonneg (sq_nonneg t) h42, mul_nonneg hj (mul_nonneg (sq_nonneg t) h33),
             mul_nonneg hj h0, pow_nonneg hj 2, pow_nonneg hj 3, pow_nonneg hj 4,
             mul_nonneg (pow_nonneg hj 2) h0, mul_nonneg (pow_nonneg hj 2) (sq_nonneg t),
             mul_nonneg (pow_nonneg hj 3) h0]

/-- (C3) as an identity: lambda_1 b_2 - q b_0 = lambda_1 (b_2 - b_0) + b_0^2 b_1. -/
theorem C3_identity (t : ℚ) : lam 1 t * b 2 t - qv t * b 0 t = lam 1 t * (b 2 t - b 0 t) + b 0 t ^ 2 * b 1 t := by
  unfold qv; ring

theorem C3 (t : ℚ) (h0 : 0 ≤ t) : qv t * b 0 t ≤ lam 1 t * b 2 t := by
  have e := C3_identity t
  have hb : b 2 t - b 0 t = 12 + 6 * t := by unfold b; ring
  have hl : 0 ≤ lam 1 t := by
    unfold lam; nlinarith [pow_nonneg (show (0 : ℚ) ≤ 1 + t by linarith) 3]
  have hb0 : 0 ≤ b 0 t := by unfold b; nlinarith
  have hb1 : 0 ≤ b 1 t := by unfold b; nlinarith
  have := mul_nonneg hl (show 0 ≤ b 2 t - b 0 t by rw [hb]; linarith)
  have := mul_nonneg (sq_nonneg (b 0 t)) hb1
  nlinarith

/-! ## The base of the induction (i = 2), D_4, and the failing D_2, as polynomials in t. -/
/-- q = 1 - 9t - 15t^2 + t^3 -/
theorem qv_eq (t : ℚ) : qv t = 1 - 9*t - 15*t^2 + 1*t^3 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(01) of S on rows {2,3} -/
theorem s2_01_eq (t : ℚ) : s2 t 0 1 = 17 + 54*t + 327*t^2 + 614*t^3 + 381*t^4 + 6*t^5 + 3*t^6 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(02) of S on rows {2,3} -/
theorem s2_02_eq (t : ℚ) : s2 t 0 2 = 12 + 42*t + 198*t^2 + 165*t^3 + 6*t^4 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(03) of S on rows {2,3} -/
theorem s2_03_eq (t : ℚ) : s2 t 0 3 = 1 + 3*t + 12*t^2 + 1*t^3 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(12) of S on rows {2,3} -/
theorem s2_12_eq (t : ℚ) : s2 t 1 2 = 31 + 129*t + 84*t^2 - 3*t^3 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(13) of S on rows {2,3} -/
theorem s2_13_eq (t : ℚ) : s2 t 1 3 = 4 + 9*t := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the minor s_2(23) of S on rows {2,3} -/
theorem s2_23_eq (t : ℚ) : s2 t 2 3 = 1 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- the invariant at the base: lambda_1 lambda_2 s_2(12) - q s_2(01) -/
theorem I2_eq (t : ℚ) : lam 1 t * lam 2 t * s2 t 1 2 - qv t * s2 t 0 1 = 479 + 4395*t + 15138*t^2 + 30056*t^3 + 39168*t^4 + 31566*t^5 + 12702*t^6 + 1308*t^7 + 153*t^8 - 9*t^9 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- (C4) as a polynomial -/
theorem C4_eq (t : ℚ) : b 1 t * b 2 t - lam 2 t - qv t = 31 + 93*t + 57*t^2 - 3*t^3 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- D_4 = m_3 m_5 - m_4^2 -/
theorem D4_eq (t : ℚ) : S t 3 0 * S t 5 0 - S t 4 0 ^ 2 = 479 + 6408*t + 34368*t^2 + 112462*t^3 + 251001*t^4 + 386964*t^5 + 405404*t^6 + 279570*t^7 + 119631*t^8 + 28362*t^9 + 3054*t^10 + 162*t^11 - 9*t^12 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

/-- D_2 = m_1 m_3 - m_2^2 -/
theorem D2_eq (t : ℚ) : S t 1 0 * S t 3 0 - S t 2 0 ^ 2 = - 1 + 6*t + 39*t^2 + 70*t^3 + 51*t^4 + 12*t^5 - 1*t^6 := by
  first | (simp [S, s2, b, lam, qv]; done) | (simp [S, s2, b, lam, qv]; ring) | (unfold qv; simp [S, s2, b, lam]; ring)

theorem s2_01_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 0 1 := by
  rw [s2_01_eq t]
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6]

theorem s2_02_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 0 2 := by
  rw [s2_02_eq t]
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]

theorem s2_03_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 0 3 := by
  rw [s2_03_eq t]
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3]

theorem s2_12_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 1 2 := by
  rw [s2_12_eq t]
  have hd : 0 ≤ (84 : ℚ) - 3 * t := by linarith
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 2) hd]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 2) hd]

theorem s2_13_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 1 3 := by
  rw [s2_13_eq t]
  first
    | linarith [pow_nonneg h0 1]
    | nlinarith [pow_nonneg h0 1]

theorem s2_23_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ s2 t 2 3 := by
  rw [s2_23_eq t]
  first
    | linarith []
    | nlinarith []

theorem I2_nonneg (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 ≤ lam 1 t * lam 2 t * s2 t 1 2 - qv t * s2 t 0 1 := by
  rw [I2_eq t]
  have hd : 0 ≤ (153 : ℚ) - 9 * t := by linarith
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8, pow_nonneg h0 9, mul_nonneg (pow_nonneg h0 8) hd]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8, pow_nonneg h0 9, mul_nonneg (pow_nonneg h0 8) hd]

theorem C4_pos (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 < b 1 t * b 2 t - lam 2 t - qv t := by
  rw [C4_eq t]
  have hd : 0 ≤ (57 : ℚ) - 3 * t := by linarith
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 2) hd]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 2) hd]

theorem D4_pos (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 0 < S t 3 0 * S t 5 0 - S t 4 0 ^ 2 := by
  rw [D4_eq t]
  have hd : 0 ≤ (162 : ℚ) - 9 * t := by linarith
  first
    | linarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8, pow_nonneg h0 9, pow_nonneg h0 10, pow_nonneg h0 11, pow_nonneg h0 12, mul_nonneg (pow_nonneg h0 11) hd]
    | nlinarith [pow_nonneg h0 1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8, pow_nonneg h0 9, pow_nonneg h0 10, pow_nonneg h0 11, pow_nonneg h0 12, mul_nonneg (pow_nonneg h0 11) hd]

/-- D_2 = -lambda_1 q: the corner minor is the whole story at n = 2. -/
theorem D2_corner (t : ℚ) : S t 1 0 * S t 3 0 - S t 2 0 ^ 2 = -(lam 1 t * qv t) := by
  rw [D2_eq t]; unfold qv lam b; ring

/-- The test it must fail: at t = 1/100, D_2 < 0, so the claim cannot start at n = 2. -/
theorem D2_neg_at_one_hundredth : S (1 / 100) 1 0 * S (1 / 100) 3 0 - S (1 / 100) 2 0 ^ 2 < 0 := by
  rw [D2_eq]; norm_num

/-- The worked example at t = 0: m_0 .. m_5 = 1, 0, 1, 4, 33, 392. -/
theorem moments_at_zero : S 0 0 0 = 1 ∧ S 0 1 0 = 0 ∧ S 0 2 0 = 1 ∧ S 0 3 0 = 4 ∧ S 0 4 0 = 33 ∧ S 0 5 0 = 392 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [S, b, lam]

end P3

#print axioms P3.caseA_sum
#print axioms P3.caseA_prod
#print axioms P3.caseA_shift
#print axioms P3.c01_01
#print axioms P3.c01_02
#print axioms P3.c01_12
#print axioms P3.c01_03
#print axioms P3.c01_13
#print axioms P3.c01_23
#print axioms P3.c12_01
#print axioms P3.c12_02
#print axioms P3.c12_03
#print axioms P3.c12_12
#print axioms P3.c12_13
#print axioms P3.c12_23
#print axioms P3.induction_step
#print axioms P3.C2
#print axioms P3.C3_identity
#print axioms P3.C3
#print axioms P3.qv_eq
#print axioms P3.s2_01_eq
#print axioms P3.s2_02_eq
#print axioms P3.s2_03_eq
#print axioms P3.s2_12_eq
#print axioms P3.s2_13_eq
#print axioms P3.s2_23_eq
#print axioms P3.I2_eq
#print axioms P3.C4_eq
#print axioms P3.D4_eq
#print axioms P3.D2_eq
#print axioms P3.s2_01_nonneg
#print axioms P3.s2_02_nonneg
#print axioms P3.s2_03_nonneg
#print axioms P3.s2_12_nonneg
#print axioms P3.s2_13_nonneg
#print axioms P3.s2_23_nonneg
#print axioms P3.I2_nonneg
#print axioms P3.C4_pos
#print axioms P3.D4_pos
#print axioms P3.D2_corner
#print axioms P3.D2_neg_at_one_hundredth
#print axioms P3.moments_at_zero
