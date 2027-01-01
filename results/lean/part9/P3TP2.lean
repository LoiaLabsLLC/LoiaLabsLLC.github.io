-- Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
-- licence terms are in the LICENSE of the record that carries it.
import Mathlib

/-!
Phase 3, kit 2: total positivity of order 2 without the general Cauchy-Binet theorem.
Certificate chat, 24 November 2026.

This Mathlib has no Cauchy-Binet theorem (kit 1b searched for it). Theorem (H) of Chapter 48 only needs the 2 x 2
case, and only to show that minors stay >= 0. So this file proves, from the definition of matrix multiplication:

* `two_mul_minor2_mul`: twice a 2 x 2 minor of A * B is the sum, over all ordered pairs of middle indices, of a
  minor of A times a minor of B (Cauchy-Binet for 2 x 2 minors, in a form with no ordering of the pairs).
* `TP2_mul`: if every entry and every 2 x 2 minor (rows i < j, columns k < l) of A and of B is >= 0, the same holds
  for A * B.
* the same property for a nonnegative diagonal matrix, a transpose, and lower and upper bidiagonal matrices;
* `rows_TP2`: if each row of S is the row above it times a TP2 matrix T, and the first row is right, all of S is TP2
  (the row step of Chapter 48);
* `hankel_TP2` and `log_convex_of_cut`: S * D * S^T is TP2, so a moment sequence that is cut this way satisfies
  m_(s+1)^2 <= m_s * m_(s+2): log-convexity.
* `not_TP2_example`: the test it must fail, a matrix with a negative 2 x 2 minor is not TP2.

The cut H = S * D * S^T itself (the path count) comes in a later kit.
Expected: no errors, no `sorry`, and every `#print axioms` line lists only propext, Classical.choice, Quot.sound.
Run (inside the Lean project): lake env lean P3TP2.lean
-/

namespace P3K2

open Matrix BigOperators

/-- The 2 x 2 minor on rows i, j and columns k, l. -/
def minor2 {r c : Type*} (A : Matrix r c ℝ) (i j : r) (k l : c) : ℝ :=
  A i k * A j l - A i l * A j k

/-- Every entry is >= 0, and every 2 x 2 minor with rows i < j and columns k < l is >= 0. -/
abbrev TP2 {r c : Type*} [LinearOrder r] [LinearOrder c] (A : Matrix r c ℝ) : Prop :=
  (∀ i k, 0 ≤ A i k) ∧ ∀ i j k l, i < j → k < l → 0 ≤ minor2 A i j k l

/-- Cauchy-Binet for 2 x 2 minors, summed over all ordered pairs (p, q). -/
theorem two_mul_minor2_mul {r s c : Type*} [Fintype s] (A : Matrix r s ℝ) (B : Matrix s c ℝ)
    (i j : r) (k l : c) :
    2 * minor2 (A * B) i j k l = ∑ p : s, ∑ q : s, minor2 A i j p q * minor2 B p q k l := by
  have e1 : (∑ p, A i p * B p k) * (∑ q, A j q * B q l)
      = ∑ p : s, ∑ q : s, A i p * A j q * (B p k * B q l) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
  have e2 : (∑ p, A i p * B p l) * (∑ q, A j q * B q k)
      = ∑ p : s, ∑ q : s, A i p * A j q * (B p l * B q k) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
  have e3 : (∑ p, A i p * B p l) * (∑ q, A j q * B q k)
      = ∑ p : s, ∑ q : s, A i q * A j p * (B p k * B q l) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
  have e4 : (∑ p, A i p * B p k) * (∑ q, A j q * B q l)
      = ∑ p : s, ∑ q : s, A i q * A j p * (B p l * B q k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
  have hR : ∑ p : s, ∑ q : s, minor2 A i j p q * minor2 B p q k l
      = ∑ p : s, ∑ q : s, (A i p * A j q * (B p k * B q l) - A i p * A j q * (B p l * B q k)
          - A i q * A j p * (B p k * B q l) + A i q * A j p * (B p l * B q k)) :=
    Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by unfold minor2; ring))
  rw [hR]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← e1, ← e2, ← e3, ← e4]
  simp only [minor2, Matrix.mul_apply]
  ring

/-- TP2 is closed under products. -/
theorem TP2_mul {r s c : Type*} [LinearOrder r] [Fintype s] [LinearOrder s] [LinearOrder c]
    {A : Matrix r s ℝ} {B : Matrix s c ℝ} (hA : TP2 A) (hB : TP2 B) : TP2 (A * B) := by
  refine ⟨fun i k => ?_, fun i j k l hij hkl => ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (hA.1 i p) (hB.1 p k))
  · have h := two_mul_minor2_mul A B i j k l
    have hs : 0 ≤ ∑ p : s, ∑ q : s, minor2 A i j p q * minor2 B p q k l := by
      apply Finset.sum_nonneg
      intro p _
      apply Finset.sum_nonneg
      intro q _
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · exact mul_nonneg (hA.2 i j p q hij hpq) (hB.2 p q k l hpq hkl)
      · subst hpq
        simp [minor2]
      · have h1 : minor2 A i j p q = - minor2 A i j q p := by unfold minor2; ring
        have h2 : minor2 B p q k l = - minor2 B q p k l := by unfold minor2; ring
        rw [h1, h2, neg_mul_neg]
        exact mul_nonneg (hA.2 i j q p hij hpq) (hB.2 q p k l hpq hkl)
    linarith

/-- TP2 passes to the transpose. -/
theorem TP2_transpose {r c : Type*} [LinearOrder r] [LinearOrder c] {A : Matrix r c ℝ}
    (hA : TP2 A) : TP2 Aᵀ := by
  refine ⟨fun i k => hA.1 k i, fun i j k l hij hkl => ?_⟩
  have h := hA.2 k l i j hkl hij
  simp only [minor2, Matrix.transpose_apply] at h ⊢
  linarith [h, mul_comm (A l i) (A k j)]

/-- A diagonal matrix with entries >= 0 is TP2. -/
theorem TP2_diagonal {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 ≤ d i) : TP2 (Matrix.diagonal d) := by
  have hent : ∀ i k, 0 ≤ Matrix.diagonal d i k := by
    intro i k
    by_cases h : i = k
    · subst h
      simp [hd]
    · simp [Matrix.diagonal_apply_ne _ h]
  refine ⟨hent, fun i j k l hij hkl => ?_⟩
  unfold minor2
  have h2 : Matrix.diagonal d i l * Matrix.diagonal d j k = 0 := by
    by_cases hil : i = l
    · have hjk : j ≠ k := by
        intro hjk
        subst hil
        subst hjk
        exact absurd (lt_trans hij hkl) (lt_irrefl _)
      simp [Matrix.diagonal_apply_ne _ hjk]
    · simp [Matrix.diagonal_apply_ne _ hil]
  rw [h2, sub_zero]
  exact mul_nonneg (hent i k) (hent j l)

/-- A lower bidiagonal matrix (nonzero only on the diagonal and just below it) with entries >= 0 is TP2. -/
theorem TP2_lower_bidiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (h0 : ∀ i k, 0 ≤ A i k)
    (hs : ∀ i l, A i l ≠ 0 → l.val ≤ i.val ∧ i.val ≤ l.val + 1) : TP2 A := by
  refine ⟨h0, fun i j k l hij hkl => ?_⟩
  unfold minor2
  have h2 : A i l * A j k = 0 := by
    by_contra hne
    have h1 := hs i l (left_ne_zero_of_mul hne)
    have h3 := hs j k (right_ne_zero_of_mul hne)
    have h4 : i.val < j.val := hij
    have h5 : k.val < l.val := hkl
    omega
  rw [h2, sub_zero]
  exact mul_nonneg (h0 i k) (h0 j l)

/-- An upper bidiagonal matrix (nonzero only on the diagonal and just above it) with entries >= 0 is TP2. -/
theorem TP2_upper_bidiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (h0 : ∀ i k, 0 ≤ A i k)
    (hs : ∀ i l, A i l ≠ 0 → i.val ≤ l.val ∧ l.val ≤ i.val + 1) : TP2 A := by
  refine ⟨h0, fun i j k l hij hkl => ?_⟩
  unfold minor2
  have h2 : A i l * A j k = 0 := by
    by_contra hne
    have h1 := hs i l (left_ne_zero_of_mul hne)
    have h3 := hs j k (right_ne_zero_of_mul hne)
    have h4 : i.val < j.val := hij
    have h5 : k.val < l.val := hkl
    omega
  rw [h2, sub_zero]
  exact mul_nonneg (h0 i k) (h0 j l)

/-- The row step of Chapter 48: each row of S is the row above it times a TP2 matrix T. If the first row is right,
every entry of S is >= 0 and every 2 x 2 minor of S (rows i < i + d, columns k < l) is >= 0. -/
theorem rows_TP2 {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : TP2 T) (S : ℕ → Fin N → ℝ)
    (h0 : ∀ k, 0 ≤ S 0 k) (hbase : ∀ d k l, k < l → 0 ≤ S 0 k * S d l - S 0 l * S d k)
    (hrec : ∀ i k, S (i + 1) k = ∑ p, S i p * T p k) :
    (∀ i k, 0 ≤ S i k) ∧ ∀ i d k l, k < l → 0 ≤ S i k * S (i + d) l - S i l * S (i + d) k := by
  have hnn : ∀ i k, 0 ≤ S i k := by
    intro i
    induction i with
    | zero => exact h0
    | succ n ih =>
      intro k
      rw [hrec]
      exact Finset.sum_nonneg (fun p _ => mul_nonneg (ih p) (hT.1 p k))
  refine ⟨hnn, ?_⟩
  intro i
  induction i with
  | zero =>
    intro d k l hkl
    simpa using hbase d k l hkl
  | succ n ih =>
    intro d k l hkl
    let A : Matrix (Fin 2) (Fin N) ℝ := Matrix.of ![S n, S (n + d)]
    have hA : TP2 A := by
      refine ⟨fun r c => ?_, fun r r' c c' hr hc => ?_⟩
      · fin_cases r <;> simp [A, hnn]
      · fin_cases r <;> fin_cases r'
        all_goals first
          | exact absurd hr (by decide)
          | simpa [A, minor2] using ih d c c' hc
    have hAT := (TP2_mul hA hT).2 0 1 k l (by decide) hkl
    have e0 : ∀ c, (A * T) 0 c = S (n + 1) c := by
      intro c
      rw [hrec]
      simp [A, Matrix.mul_apply]
    have e1 : ∀ c, (A * T) 1 c = S (n + 1 + d) c := by
      intro c
      rw [show n + 1 + d = n + d + 1 by omega, hrec]
      simp [A, Matrix.mul_apply]
    unfold minor2 at hAT
    rw [e0, e0, e1, e1] at hAT
    exact hAT

/-- The first row of the path table is (1, 0, 0, ...), so its minors with any later row are >= 0. -/
theorem base_single {N : ℕ} (S : ℕ → Fin N → ℝ) (h0 : ∀ k, S 0 k = if k.val = 0 then 1 else 0)
    (hnn : ∀ d k, 0 ≤ S d k) : ∀ d k l, k < l → 0 ≤ S 0 k * S d l - S 0 l * S d k := by
  intro d k l hkl
  have hl : l.val ≠ 0 := by
    have : k.val < l.val := hkl
    omega
  rw [h0 k, h0 l, if_neg hl, zero_mul, sub_zero]
  split_ifs
  · rw [one_mul]
    exact hnn d l
  · rw [zero_mul]

/-- The rows of S, made into a matrix, are TP2. -/
theorem rows_matrix_TP2 {M N : ℕ} (S : ℕ → Fin N → ℝ)
    (hS : (∀ i k, 0 ≤ S i k) ∧ ∀ i d k l, k < l → 0 ≤ S i k * S (i + d) l - S i l * S (i + d) k) :
    TP2 (Matrix.of (fun (i : Fin M) (k : Fin N) => S i.val k)) := by
  refine ⟨fun i k => by simpa using hS.1 i.val k, fun i j k l hij hkl => ?_⟩
  have hd : j.val = i.val + (j.val - i.val) := by
    have : i.val < j.val := hij
    omega
  have h := hS.2 i.val (j.val - i.val) k l hkl
  rw [← hd] at h
  simpa [minor2] using h

/-- The cut H = S * D * S^T of Chapter 48 is TP2. -/
theorem hankel_TP2 {M N : ℕ} (R : Matrix (Fin M) (Fin N) ℝ) (hR : TP2 R) (D : Fin N → ℝ)
    (hD : ∀ k, 0 ≤ D k) : TP2 (R * Matrix.diagonal D * Rᵀ) :=
  TP2_mul (TP2_mul hR (TP2_diagonal D hD)) (TP2_transpose hR)

/-- Log-convexity: if the moments are cut as H = S * D * S^T, then m_(s+1)^2 <= m_s * m_(s+2). -/
theorem log_convex_of_cut {M N : ℕ} (R : Matrix (Fin M) (Fin N) ℝ) (hR : TP2 R) (D : Fin N → ℝ)
    (hD : ∀ k, 0 ≤ D k) (m : ℕ → ℝ)
    (hm : ∀ a b : Fin M, (R * Matrix.diagonal D * Rᵀ) a b = m (a.val + b.val))
    (a b : Fin M) (ha : a.val + 1 < M) (hb : b.val + 1 < M) :
    m (a.val + b.val + 1) ^ 2 ≤ m (a.val + b.val) * m (a.val + b.val + 2) := by
  have h := (hankel_TP2 R hR D hD).2 a ⟨a.val + 1, ha⟩ b ⟨b.val + 1, hb⟩
    (by show a.val < a.val + 1; omega) (by show b.val < b.val + 1; omega)
  unfold minor2 at h
  rw [hm, hm, hm, hm] at h
  have e1 : a.val + (b.val + 1) = a.val + b.val + 1 := by omega
  have e2 : a.val + 1 + b.val = a.val + b.val + 1 := by omega
  have e3 : a.val + 1 + (b.val + 1) = a.val + b.val + 2 := by omega
  simp only [Fin.val_mk, e1, e2, e3] at h
  nlinarith [h]

/-- The test it must fail: the matrix with rows (1, 2) and (3, 1) has the minor 1 - 6 = -5, so it is not TP2. -/
theorem not_TP2_example : ¬ TP2 (!![1, 2; 3, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h1 := h.2 0 1 0 1 (by decide) (by decide)
  norm_num [minor2] at h1

end P3K2

#print axioms P3K2.two_mul_minor2_mul
#print axioms P3K2.TP2_mul
#print axioms P3K2.TP2_transpose
#print axioms P3K2.TP2_diagonal
#print axioms P3K2.TP2_lower_bidiag
#print axioms P3K2.TP2_upper_bidiag
#print axioms P3K2.rows_TP2
#print axioms P3K2.base_single
#print axioms P3K2.rows_matrix_TP2
#print axioms P3K2.hankel_TP2
#print axioms P3K2.log_convex_of_cut
#print axioms P3K2.not_TP2_example
