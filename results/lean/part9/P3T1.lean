-- Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
-- licence terms are in the LICENSE of the record that carries it.
import Mathlib

/-!
Phase 3, kit 4: the thirteenth chain, t1t1t1, in Lean 4.
Certificate chat, 24 November 2026. Written by gen_t1.py.

Parts 1 and 2 (namespaces P3K2 and P3K3) are kit 3's file P3Cut.lean, copied byte for byte (compiled on the
desktop, log e4a6c3b9d7bbc8d9). Part 3 (namespace P3K4) is new: the row-pair induction of Chapter 48 for a chain whose
production matrix has one bad corner (`one_corner_rows`), the Hankel minors as sums over row minors
(`hankel_minor`), the general theorem `log_convex_one_corner`, and its instance `log_convex_t1t1t1`: on
0 <= t <= 1/2, m_(s+1)^2 <= m_s m_(s+2) for every s except s = 1. With kit 3 this covers all 13 chains.

Expected: no errors, no `sorry`, and every `#print axioms` line lists only propext, Classical.choice, Quot.sound.
Run (inside the Lean project): lake env lean P3T1.lean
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

/-! ## Kit 3: the path table, the cut of the moments, and log-convexity for the chains -/

namespace P3K3

open Matrix P3K2 BigOperators

noncomputable section

/-- The production matrix of a chain, on heights a, c in ℕ: b c on the diagonal (a = c), 1 just above it (a + 1 = c),
lam a just below it (a = c + 1). Written as a sum of three cases so that each case can be read off alone. -/
def Jn (b lam : ℕ → ℝ) (a c : ℕ) : ℝ :=
  (if a = c then b c else 0) + (if a + 1 = c then 1 else 0) + (if a = c + 1 then lam a else 0)

/-- The same matrix cut to heights 0 .. N. -/
def JT (N : ℕ) (b lam : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i k => Jn b lam i.val k.val

/-- The path table of Chapter 1: P b lam n k is the weighted sum of the paths from height 0 to height k in n steps
(up steps weigh 1, level steps at height k weigh b k, down steps from height k + 1 weigh lam (k + 1)).
The moments are m_n = P b lam n 0. -/
def P (b lam : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else P b lam n (k - 1)) + P b lam n k * b k + P b lam n (k + 1) * lam (k + 1)

/-- The products D k = lam 1 * ... * lam k (D 0 = 1). -/
def Dn (lam : ℕ → ℝ) (k : ℕ) : ℝ := ∏ h ∈ Finset.range k, lam (h + 1)

def Dv (N : ℕ) (lam : ℕ → ℝ) : Fin (N + 1) → ℝ := fun k => Dn lam k.val

/-- Row r of the power J^r: the path table read off the cut matrix. -/
def Srow (N : ℕ) (b lam : ℕ → ℝ) (r : ℕ) (k : Fin (N + 1)) : ℝ := (JT N b lam ^ r) 0 k

theorem Dn_zero (lam : ℕ → ℝ) : Dn lam 0 = 1 := by
  simp [Dn]

theorem Dn_succ (lam : ℕ → ℝ) (k : ℕ) : Dn lam (k + 1) = Dn lam k * lam (k + 1) := by
  unfold Dn
  rw [Finset.prod_range_succ]

/-- A path of n steps cannot rise above height n. -/
theorem P_above (b lam : ℕ → ℝ) : ∀ n k, n < k → P b lam n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [P, hk0]
  | succ n ih =>
    intro k hk
    have hk0 : ¬ (k = 0) := by omega
    simp only [P]
    rw [if_neg hk0, ih (k - 1) (by omega), ih k (by omega), ih (k + 1) (by omega)]
    ring

/-- One column of the production matrix, summed against a row v that vanishes at L. -/
theorem sum_Jn (b lam v : ℕ → ℝ) (L k : ℕ) (hk : k < L) (hv : v L = 0) :
    ∑ p ∈ Finset.range L, v p * Jn b lam p k
      = (if k = 0 then 0 else v (k - 1)) + v k * b k + v (k + 1) * lam (k + 1) := by
  have hsplit : ∀ p, v p * Jn b lam p k
      = v p * (if p = k then b k else 0) + v p * (if p + 1 = k then 1 else 0)
        + v p * (if p = k + 1 then lam p else 0) := by
    intro p
    unfold Jn
    ring
  have s1 : ∑ p ∈ Finset.range L, v p * (if p = k then b k else 0) = v k * b k := by
    have hrw : ∀ p, v p * (if p = k then b k else 0) = if p = k then v p * b k else 0 := by
      intro p
      by_cases hp : p = k
      · rw [if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, mul_zero]
    rw [Finset.sum_congr rfl (fun p _ => hrw p), Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_range.mpr hk)]
  have s2 : ∑ p ∈ Finset.range L, v p * (if p + 1 = k then 1 else 0) = if k = 0 then 0 else v (k - 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < L := by omega
      have hrw : ∀ p, v p * (if p + 1 = k' + 1 then (1 : ℝ) else 0) = if p = k' then v p else 0 := by
        intro p
        by_cases hp : p = k'
        · have hp' : p + 1 = k' + 1 := by omega
          rw [if_pos hp', if_pos hp, mul_one]
        · have hp' : ¬ (p + 1 = k' + 1) := by omega
          rw [if_neg hp', if_neg hp, mul_zero]
      rw [Finset.sum_congr rfl (fun p _ => hrw p), Finset.sum_ite_eq']
      have hne : ¬ (k' + 1 = 0) := by omega
      rw [if_pos (Finset.mem_range.mpr hk'), if_neg hne, Nat.add_sub_cancel]
  have s3 : ∑ p ∈ Finset.range L, v p * (if p = k + 1 then lam p else 0) = v (k + 1) * lam (k + 1) := by
    have hrw : ∀ p, v p * (if p = k + 1 then lam p else 0) = if p = k + 1 then v p * lam p else 0 := by
      intro p
      by_cases hp : p = k + 1
      · rw [if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, mul_zero]
    rw [Finset.sum_congr rfl (fun p _ => hrw p), Finset.sum_ite_eq']
    by_cases h : k + 1 < L
    · rw [if_pos (Finset.mem_range.mpr h)]
    · have hL : k + 1 = L := by omega
      have hm : ¬ (k + 1 ∈ Finset.range L) := by
        rw [Finset.mem_range]
        exact h
      rw [if_neg hm, hL, hv, zero_mul]
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, s3]
  ring

/-- The cut matrix gives the true path table as long as n <= N: the cut at height N is never reached. -/
theorem J_pow_row (N : ℕ) (b lam : ℕ → ℝ) :
    ∀ n, n ≤ N → ∀ k : Fin (N + 1), (JT N b lam ^ n) 0 k = P b lam n k.val := by
  intro n
  induction n with
  | zero =>
    intro _ k
    rw [pow_zero]
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext (by simp [hk])
      subst hk0
      simp [P]
    · have hne : (0 : Fin (N + 1)) ≠ k := fun h => hk (by subst h; simp)
      rw [Matrix.one_apply_ne hne]
      simp [P, hk]
  | succ n ih =>
    intro hn k
    rw [pow_succ, Matrix.mul_apply]
    have e : ∀ p : Fin (N + 1),
        (JT N b lam ^ n) 0 p * JT N b lam p k = P b lam n p.val * Jn b lam p.val k.val := by
      intro p
      rw [ih (by omega) p]
      rfl
    rw [Finset.sum_congr rfl (fun p _ => e p)]
    rw [show (∑ p : Fin (N + 1), P b lam n p.val * Jn b lam p.val k.val)
        = ∑ p ∈ Finset.range (N + 1), P b lam n p * Jn b lam p k.val
        from Fin.sum_univ_eq_sum_range (fun p => P b lam n p * Jn b lam p k.val) (N + 1)]
    rw [sum_Jn b lam (P b lam n) (N + 1) k.val k.isLt (P_above b lam n (N + 1) (by omega))]
    first
      | rfl
      | simp only [P]

/-- The production matrix times D is symmetric: Jn a c * D c = D a * Jn c a. -/
theorem Jn_sym (b lam : ℕ → ℝ) (a c : ℕ) : Jn b lam a c * Dn lam c = Dn lam a * Jn b lam c a := by
  unfold Jn
  by_cases h1 : a = c
  · subst h1
    ring
  by_cases h2 : a + 1 = c
  · subst h2
    have e1 : ¬ (a = a + 1) := by omega
    have e2 : ¬ (a = a + 1 + 1) := by omega
    have e3 : ¬ (a + 1 = a) := by omega
    have e4 : ¬ (a + 1 + 1 = a) := by omega
    have e5 : a + 1 = a + 1 := rfl
    rw [if_neg e1, if_pos e5, if_neg e2, if_neg e3, if_neg e4, if_pos e5, Dn_succ]
    ring
  by_cases h3 : a = c + 1
  · subst h3
    have g1 : ¬ (c + 1 = c) := by omega
    have g2 : ¬ (c + 1 + 1 = c) := by omega
    have g3 : ¬ (c = c + 1) := by omega
    have g4 : ¬ (c = c + 1 + 1) := by omega
    have g5 : c + 1 = c + 1 := rfl
    rw [if_neg g1, if_neg g2, if_pos g5, if_neg g3, if_pos g5, if_neg g4, Dn_succ]
    ring
  have g1 : ¬ (c = a) := fun h => h1 h.symm
  have g2 : ¬ (c + 1 = a) := fun h => h3 h.symm
  have g3 : ¬ (c = a + 1) := fun h => h2 h.symm
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg g1, if_neg g2, if_neg g3]
  ring

theorem J_sym (N : ℕ) (b lam : ℕ → ℝ) :
    JT N b lam * diagonal (Dv N lam) = diagonal (Dv N lam) * (JT N b lam)ᵀ := by
  ext i k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  exact Jn_sym b lam i.val k.val

theorem J_pow_sym (N : ℕ) (b lam : ℕ → ℝ) (n : ℕ) :
    JT N b lam ^ n * diagonal (Dv N lam) = diagonal (Dv N lam) * (JT N b lam ^ n)ᵀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, J_sym, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← Matrix.transpose_mul,
      ← pow_succ', ← pow_succ]

/-- Turning a path round: the weight of the paths from k down to 0 is D k times the weight of those from 0 up to k. -/
theorem J_pow_col (N : ℕ) (b lam : ℕ → ℝ) (n : ℕ) (k : Fin (N + 1)) :
    (JT N b lam ^ n) k 0 = Dn lam k.val * (JT N b lam ^ n) 0 k := by
  have h := congrFun (congrFun (J_pow_sym N b lam n) k) 0
  have h0 : Dv N lam 0 = 1 := by
    first
      | (unfold Dv; simp [Dn_zero]; done)
      | (simp [Dv, Dn]; done)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, h0, mul_one] at h
  exact h

/-- The cut (Chapter 48): m_(i+j) = the sum over k of S_(i,k) D_k S_(j,k), for the cut matrix. -/
theorem moment_cut (N : ℕ) (b lam : ℕ → ℝ) (i j : ℕ) :
    (JT N b lam ^ (i + j)) 0 0
      = ∑ k : Fin (N + 1), (JT N b lam ^ i) 0 k * Dn lam k.val * (JT N b lam ^ j) 0 k := by
  rw [pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [J_pow_col]
  ring

/-- The cut for the path sums themselves: m_(i+j) = sum over k of P_(i,k) D_k P_(j,k). -/
theorem path_cut (b lam : ℕ → ℝ) (i j : ℕ) :
    P b lam (i + j) 0 = ∑ k : Fin (i + j + 1), P b lam i k.val * Dn lam k.val * P b lam j k.val := by
  have e0 : (JT (i + j) b lam ^ (i + j)) 0 0 = P b lam (i + j) 0 := by
    first
      | exact J_pow_row (i + j) b lam (i + j) (le_refl _) 0
      | simpa using J_pow_row (i + j) b lam (i + j) (le_refl _) 0
  rw [← e0, moment_cut]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [J_pow_row (i + j) b lam i (by omega) k, J_pow_row (i + j) b lam j (by omega) k]

theorem pow_entries_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i k, 0 ≤ A i k) :
    ∀ d i k, 0 ≤ (A ^ d) i k := by
  intro d
  induction d with
  | zero =>
    intro i k
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  | succ d ih =>
    intro i k
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (ih i p) (hA p k))

theorem Jn_diag (b lam : ℕ → ℝ) (a : ℕ) : Jn b lam a a = b a := by
  have e1 : ¬ (a + 1 = a) := by omega
  have e2 : ¬ (a = a + 1) := by omega
  unfold Jn
  first
    | (simp [e1, e2]; done)
    | (rw [if_pos rfl, if_neg e1, if_neg e2]; ring)

theorem Jn_up (b lam : ℕ → ℝ) (a : ℕ) : Jn b lam a (a + 1) = 1 := by
  have e1 : ¬ (a = a + 1) := by omega
  have e2 : ¬ (a = a + 1 + 1) := by omega
  unfold Jn
  first
    | (simp [e1, e2]; done)
    | (rw [if_neg e1, if_pos rfl, if_neg e2]; ring)

theorem Jn_down (b lam : ℕ → ℝ) (a : ℕ) : Jn b lam (a + 1) a = lam (a + 1) := by
  have e1 : ¬ (a + 1 = a) := by omega
  have e2 : ¬ (a + 1 + 1 = a) := by omega
  unfold Jn
  first
    | (simp [e1, e2]; done)
    | (rw [if_neg e1, if_neg e2, if_pos rfl]; ring)

theorem Jn_support (b lam : ℕ → ℝ) (a c : ℕ) (h : Jn b lam a c ≠ 0) : c ≤ a + 1 ∧ a ≤ c + 1 := by
  by_contra hn
  apply h
  have e1 : ¬ (a = c) := by omega
  have e2 : ¬ (a + 1 = c) := by omega
  have e3 : ¬ (a = c + 1) := by omega
  unfold Jn
  first
    | (simp [e1, e2, e3]; done)
    | (rw [if_neg e1, if_neg e2, if_neg e3]; ring)

/-- A tridiagonal matrix with entries >= 0 is TP2 as soon as every corner minor b_h b_(h+1) - lam_(h+1) is >= 0:
every other 2 x 2 minor has a zero in its second product. -/
theorem J_TP2 (N : ℕ) (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc : ∀ h, lam (h + 1) ≤ b h * b (h + 1)) : TP2 (JT N b lam) := by
  have hent : ∀ a c : ℕ, 0 ≤ Jn b lam a c := by
    intro a c
    unfold Jn
    have t1 : 0 ≤ (if a = c then b c else 0) := by
      split_ifs
      · exact hb c
      · exact le_refl 0
    have t2 : (0 : ℝ) ≤ (if a + 1 = c then 1 else 0) := by
      split_ifs
      · exact zero_le_one
      · exact le_refl 0
    have t3 : 0 ≤ (if a = c + 1 then lam a else 0) := by
      split_ifs
      · exact hl a
      · exact le_refl 0
    linarith
  have hmin : ∀ a a' c c' : ℕ, a < a' → c < c' →
      Jn b lam a c' * Jn b lam a' c ≤ Jn b lam a c * Jn b lam a' c' := by
    intro a a' c c' ha hcc
    by_cases hcase : a' = a + 1 ∧ c = a ∧ c' = a + 1
    · obtain ⟨h1, h2, h3⟩ := hcase
      subst h1
      subst h2
      subst h3
      rw [Jn_up, Jn_down, Jn_diag, Jn_diag, one_mul]
      exact hc _
    · have hz : Jn b lam a c' * Jn b lam a' c = 0 := by
        by_contra hne
        have s1 := Jn_support b lam a c' (left_ne_zero_of_mul hne)
        have s2 := Jn_support b lam a' c (right_ne_zero_of_mul hne)
        exact hcase (by omega)
      rw [hz]
      exact mul_nonneg (hent a c) (hent a' c')
  refine ⟨fun i k => hent i.val k.val, fun i j k l hij hkl => ?_⟩
  have h := hmin i.val j.val k.val l.val hij hkl
  show 0 ≤ Jn b lam i.val k.val * Jn b lam j.val l.val - Jn b lam i.val l.val * Jn b lam j.val k.val
  linarith

theorem Srow_zero (N : ℕ) (b lam : ℕ → ℝ) (k : Fin (N + 1)) :
    Srow N b lam 0 k = if k.val = 0 then 1 else 0 := by
  unfold Srow
  rw [J_pow_row N b lam 0 (Nat.zero_le N) k]
  simp only [P]

theorem Srow_succ (N : ℕ) (b lam : ℕ → ℝ) (i : ℕ) (k : Fin (N + 1)) :
    Srow N b lam (i + 1) k = ∑ p, Srow N b lam i p * JT N b lam p k := by
  unfold Srow
  rw [pow_succ, Matrix.mul_apply]

/-- Theorem (H) for 2 x 2 minors, for the cut matrix: if the production matrix is TP2, the moments are log-convex. -/
theorem log_convex_truncated (N : ℕ) (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc : ∀ h, lam (h + 1) ≤ b h * b (h + 1)) (s : ℕ) :
    ((JT N b lam ^ (s + 1)) 0 0) ^ 2 ≤ (JT N b lam ^ s) 0 0 * (JT N b lam ^ (s + 2)) 0 0 := by
  have hT := J_TP2 N b lam hb hl hc
  have hnn : ∀ d k, 0 ≤ Srow N b lam d k := fun d k => pow_entries_nonneg (JT N b lam) hT.1 d 0 k
  have hrows := rows_TP2 (JT N b lam) hT (Srow N b lam) (fun k => hnn 0 k)
    (base_single (Srow N b lam) (Srow_zero N b lam) hnn) (Srow_succ N b lam)
  have hR := rows_matrix_TP2 (M := s + 2) (Srow N b lam) hrows
  have hD : ∀ k, 0 ≤ Dv N lam k := by
    intro k
    unfold Dv Dn
    exact Finset.prod_nonneg (fun h _ => hl (h + 1))
  have hm : ∀ a c : Fin (s + 2),
      (Matrix.of (fun (i : Fin (s + 2)) (k : Fin (N + 1)) => Srow N b lam i.val k) * diagonal (Dv N lam)
        * (Matrix.of (fun (i : Fin (s + 2)) (k : Fin (N + 1)) => Srow N b lam i.val k))ᵀ) a c
        = (fun n => (JT N b lam ^ n) 0 0) (a.val + c.val) := by
    intro a c
    show _ = (JT N b lam ^ (a.val + c.val)) 0 0
    rw [moment_cut, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rfl
  have h := log_convex_of_cut _ hR (Dv N lam) hD (fun n => (JT N b lam ^ n) 0 0) hm
    ⟨0, by omega⟩ ⟨s, by omega⟩ (by show 0 + 1 < s + 2; omega) (by show s + 1 < s + 2; omega)
  simp only [Fin.val_mk, zero_add] at h
  exact h

/-- Theorem (H) for 2 x 2 minors, for the path sums: m_(s+1)^2 <= m_s m_(s+2) for every s. -/
theorem log_convex_paths (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc : ∀ h, lam (h + 1) ≤ b h * b (h + 1)) (s : ℕ) :
    P b lam (s + 1) 0 ^ 2 ≤ P b lam s 0 * P b lam (s + 2) 0 := by
  have h := log_convex_truncated (s + 2) b lam hb hl hc s
  have e0 : (JT (s + 2) b lam ^ s) 0 0 = P b lam s 0 := by
    first
      | exact J_pow_row (s + 2) b lam s (by omega) 0
      | simpa using J_pow_row (s + 2) b lam s (by omega) 0
  have e1 : (JT (s + 2) b lam ^ (s + 1)) 0 0 = P b lam (s + 1) 0 := by
    first
      | exact J_pow_row (s + 2) b lam (s + 1) (by omega) 0
      | simpa using J_pow_row (s + 2) b lam (s + 1) (by omega) 0
  have e2 : (JT (s + 2) b lam ^ (s + 2)) 0 0 = P b lam (s + 2) 0 := by
    first
      | exact J_pow_row (s + 2) b lam (s + 2) (le_refl _) 0
      | simpa using J_pow_row (s + 2) b lam (s + 2) (le_refl _) 0
  rw [e0, e1, e2] at h
  exact h

/-! ### The chains: b_h = 2h^2 + (X+Y+Z-1)h + d and lam_h = h(h+X-1)(h+Y-1)(h+Z-1) -/

def bch (X Y Z d : ℝ) (h : ℕ) : ℝ := 2 * (h : ℝ) ^ 2 + (X + Y + Z - 1) * (h : ℝ) + d

def lch (X Y Z : ℝ) (h : ℕ) : ℝ := (h : ℝ) * ((h : ℝ) + X - 1) * ((h : ℝ) + Y - 1) * ((h : ℝ) + Z - 1)

theorem bch_nonneg (X Y Z d : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hd : 0 ≤ d) (h : ℕ) :
    0 ≤ bch X Y Z d h := by
  unfold bch
  cases h with
  | zero =>
    first
      | (simpa using hd)
      | (push_cast; linarith)
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    nlinarith [mul_nonneg hj hX, mul_nonneg hj hY, mul_nonneg hj hZ, sq_nonneg (j : ℝ)]

theorem lch_nonneg (X Y Z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h : ℕ) : 0 ≤ lch X Y Z h := by
  unfold lch
  cases h with
  | zero => simp
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    have a0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have a1 : (0 : ℝ) ≤ (j : ℝ) + 1 + X - 1 := by linarith
    have a2 : (0 : ℝ) ≤ (j : ℝ) + 1 + Y - 1 := by linarith
    have a3 : (0 : ℝ) ≤ (j : ℝ) + 1 + Z - 1 := by linarith
    first
      | exact mul_nonneg (mul_nonneg (mul_nonneg a0 a1) a2) a3
      | nlinarith [mul_nonneg (mul_nonneg (mul_nonneg a0 a1) a2) a3]

/-- Chain t1111t: X = (2 * t), Y = (2), Z = (2), d = (1 + 2 * t). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_t1111t (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (2 * t) (2) (2) (h + 1) ≤ bch (2 * t) (2) (2) (1 + 2 * t) h * bch (2 * t) (2) (2) (1 + 2 * t) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (2 * t) (2) (2) (1 + 2 * t) 0 * bch (2 * t) (2) (2) (1 + 2 * t) (0 + 1) - lch (2 * t) (2) (2) (0 + 1)
        = 6 + 8 * t ^ 1 + 8 * t ^ 2 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (2 * t) (2) (2) (1 + 2 * t) (j + 1) * bch (2 * t) (2) (2) (1 + 2 * t) (j + 1 + 1) - lch (2 * t) (2) (2) (j + 1 + 1)
        = 72 + 60 * t ^ 1 + 24 * t ^ 2 + 132 * (j : ℝ) ^ 1 + 86 * ((j : ℝ) ^ 1 * t ^ 1) + 20 * ((j : ℝ) ^ 1 * t ^ 2) + 90 * (j : ℝ) ^ 2 + 40 * ((j : ℝ) ^ 2 * t ^ 1) + 4 * ((j : ℝ) ^ 2 * t ^ 2) + 27 * (j : ℝ) ^ 3 + 6 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain t1111t: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_t1111t (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (2 * t) (2) (2) (1 + 2 * t)) (lch (2 * t) (2) (2)) (s + 1) 0 ^ 2 ≤ P (bch (2 * t) (2) (2) (1 + 2 * t)) (lch (2 * t) (2) (2)) s 0 * P (bch (2 * t) (2) (2) (1 + 2 * t)) (lch (2 * t) (2) (2)) (s + 2) 0 :=
  log_convex_paths (bch (2 * t) (2) (2) (1 + 2 * t)) (lch (2 * t) (2) (2))
    (bch_nonneg (2 * t) (2) (2) (1 + 2 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (2 * t) (2) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_t1111t t ht) s

/-- Chain t11t11: X = (1 + t), Y = (2), Z = (1 + t), d = (2 + t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_t11t11 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (2) (1 + t) (h + 1) ≤ bch (1 + t) (2) (1 + t) (2 + t ^ 2) h * bch (1 + t) (2) (1 + t) (2 + t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (2) (1 + t) (2 + t ^ 2) 0 * bch (1 + t) (2) (1 + t) (2 + t ^ 2) (0 + 1) - lch (1 + t) (2) (1 + t) (0 + 1)
        = 12 + 7 * t ^ 2 + 2 * t ^ 3 + 1 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (2) (1 + t) (2 + t ^ 2) (j + 1) * bch (1 + t) (2) (1 + t) (2 + t ^ 2) (j + 1 + 1) - lch (1 + t) (2) (1 + t) (j + 1 + 1)
        = 88 + 36 * t ^ 1 + 25 * t ^ 2 + 6 * t ^ 3 + 1 * t ^ 4 + 145 * (j : ℝ) ^ 1 + 64 * ((j : ℝ) ^ 1 * t ^ 1) + 25 * ((j : ℝ) ^ 1 * t ^ 2) + 4 * ((j : ℝ) ^ 1 * t ^ 3) + 93 * (j : ℝ) ^ 2 + 34 * ((j : ℝ) ^ 2 * t ^ 1) + 7 * ((j : ℝ) ^ 2 * t ^ 2) + 27 * (j : ℝ) ^ 3 + 6 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain t11t11: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_t11t11 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (2) (1 + t) (2 + t ^ 2)) (lch (1 + t) (2) (1 + t)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (2) (1 + t) (2 + t ^ 2)) (lch (1 + t) (2) (1 + t)) s 0 * P (bch (1 + t) (2) (1 + t) (2 + t ^ 2)) (lch (1 + t) (2) (1 + t)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (2) (1 + t) (2 + t ^ 2)) (lch (1 + t) (2) (1 + t))
    (bch_nonneg (1 + t) (2) (1 + t) (2 + t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (2) (1 + t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_t11t11 t ht) s

/-- Chain t1t11t: X = (2 * t), Y = (1 + t), Z = (2), d = (1 + t + t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_t1t11t (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (2 * t) (1 + t) (2) (h + 1) ≤ bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) h * bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) 0 * bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) (0 + 1) - lch (2 * t) (1 + t) (2) (0 + 1)
        = 5 + 5 * t ^ 1 + 6 * t ^ 2 + 5 * t ^ 3 + 1 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) (j + 1) * bch (2 * t) (1 + t) (2) (1 + t + t ^ 2) (j + 1 + 1) - lch (2 * t) (1 + t) (2) (j + 1 + 1)
        = 53 + 57 * t ^ 1 + 34 * t ^ 2 + 11 * t ^ 3 + 1 * t ^ 4 + 100 * (j : ℝ) ^ 1 + 93 * ((j : ℝ) ^ 1 * t ^ 1) + 39 * ((j : ℝ) ^ 1 * t ^ 2) + 6 * ((j : ℝ) ^ 1 * t ^ 3) + 73 * (j : ℝ) ^ 2 + 50 * ((j : ℝ) ^ 2 * t ^ 1) + 11 * ((j : ℝ) ^ 2 * t ^ 2) + 24 * (j : ℝ) ^ 3 + 9 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain t1t11t: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_t1t11t (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (2 * t) (1 + t) (2) (1 + t + t ^ 2)) (lch (2 * t) (1 + t) (2)) (s + 1) 0 ^ 2 ≤ P (bch (2 * t) (1 + t) (2) (1 + t + t ^ 2)) (lch (2 * t) (1 + t) (2)) s 0 * P (bch (2 * t) (1 + t) (2) (1 + t + t ^ 2)) (lch (2 * t) (1 + t) (2)) (s + 2) 0 :=
  log_convex_paths (bch (2 * t) (1 + t) (2) (1 + t + t ^ 2)) (lch (2 * t) (1 + t) (2))
    (bch_nonneg (2 * t) (1 + t) (2) (1 + t + t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (2 * t) (1 + t) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_t1t11t t ht) s

/-- Chain tt1tt1: X = (1 + t), Y = (1 + t), Z = (2 * t), d = (1 + 2 * t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_tt1tt1 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (1 + t) (2 * t) (h + 1) ≤ bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) h * bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) 0 * bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) (0 + 1) - lch (1 + t) (1 + t) (2 * t) (0 + 1)
        = 4 + 2 * t ^ 1 + 6 * t ^ 2 + 6 * t ^ 3 + 4 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) (j + 1) * bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) (j + 1 + 1) - lch (1 + t) (1 + t) (2 * t) (j + 1 + 1)
        = 36 + 52 * t ^ 1 + 44 * t ^ 2 + 20 * t ^ 3 + 4 * t ^ 4 + 71 * (j : ℝ) ^ 1 + 96 * ((j : ℝ) ^ 1 * t ^ 1) + 57 * ((j : ℝ) ^ 1 * t ^ 2) + 14 * ((j : ℝ) ^ 1 * t ^ 3) + 57 * (j : ℝ) ^ 2 + 58 * ((j : ℝ) ^ 2 * t ^ 1) + 19 * ((j : ℝ) ^ 2 * t ^ 2) + 21 * (j : ℝ) ^ 3 + 12 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain tt1tt1: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_tt1tt1 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2)) (lch (1 + t) (1 + t) (2 * t)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2)) (lch (1 + t) (1 + t) (2 * t)) s 0 * P (bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2)) (lch (1 + t) (1 + t) (2 * t)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2)) (lch (1 + t) (1 + t) (2 * t))
    (bch_nonneg (1 + t) (1 + t) (2 * t) (1 + 2 * t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (1 + t) (2 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_tt1tt1 t ht) s

/-- Chain ttt111: X = (1 + t), Y = (2 * t), Z = (2), d = (3 * t). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_ttt111 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (2 * t) (2) (h + 1) ≤ bch (1 + t) (2 * t) (2) (3 * t) h * bch (1 + t) (2 * t) (2) (3 * t) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (2 * t) (2) (3 * t) 0 * bch (1 + t) (2 * t) (2) (3 * t) (0 + 1) - lch (1 + t) (2 * t) (2) (0 + 1)
        = 8 * t ^ 1 + 14 * t ^ 2 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (2 * t) (2) (3 * t) (j + 1) * bch (1 + t) (2 * t) (2) (3 * t) (j + 1 + 1) - lch (1 + t) (2 * t) (2) (j + 1 + 1)
        = 36 + 78 * t ^ 1 + 42 * t ^ 2 + 84 * (j : ℝ) ^ 1 + 119 * ((j : ℝ) ^ 1 * t ^ 1) + 35 * ((j : ℝ) ^ 1 * t ^ 2) + 69 * (j : ℝ) ^ 2 + 58 * ((j : ℝ) ^ 2 * t ^ 1) + 7 * ((j : ℝ) ^ 2 * t ^ 2) + 24 * (j : ℝ) ^ 3 + 9 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain ttt111: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_ttt111 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (2 * t) (2) (3 * t)) (lch (1 + t) (2 * t) (2)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (2 * t) (2) (3 * t)) (lch (1 + t) (2 * t) (2)) s 0 * P (bch (1 + t) (2 * t) (2) (3 * t)) (lch (1 + t) (2 * t) (2)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (2 * t) (2) (3 * t)) (lch (1 + t) (2 * t) (2))
    (bch_nonneg (1 + t) (2 * t) (2) (3 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (2 * t) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_ttt111 t ht) s

/-- Chain ttt11t: X = (2 * t), Y = (2 * t), Z = (2), d = (2 * t + t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_ttt11t (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (2 * t) (2 * t) (2) (h + 1) ≤ bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) h * bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) 0 * bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) (0 + 1) - lch (2 * t) (2 * t) (2) (0 + 1)
        = 6 * t ^ 1 + 7 * t ^ 2 + 8 * t ^ 3 + 1 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) (j + 1) * bch (2 * t) (2 * t) (2) (2 * t + t ^ 2) (j + 1 + 1) - lch (2 * t) (2 * t) (2) (j + 1 + 1)
        = 24 + 66 * t ^ 1 + 49 * t ^ 2 + 16 * t ^ 3 + 1 * t ^ 4 + 60 * (j : ℝ) ^ 1 + 112 * ((j : ℝ) ^ 1 * t ^ 1) + 58 * ((j : ℝ) ^ 1 * t ^ 2) + 8 * ((j : ℝ) ^ 1 * t ^ 3) + 54 * (j : ℝ) ^ 2 + 64 * ((j : ℝ) ^ 2 * t ^ 1) + 16 * ((j : ℝ) ^ 2 * t ^ 2) + 21 * (j : ℝ) ^ 3 + 12 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain ttt11t: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_ttt11t (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (2 * t) (2 * t) (2) (2 * t + t ^ 2)) (lch (2 * t) (2 * t) (2)) (s + 1) 0 ^ 2 ≤ P (bch (2 * t) (2 * t) (2) (2 * t + t ^ 2)) (lch (2 * t) (2 * t) (2)) s 0 * P (bch (2 * t) (2 * t) (2) (2 * t + t ^ 2)) (lch (2 * t) (2 * t) (2)) (s + 2) 0 :=
  log_convex_paths (bch (2 * t) (2 * t) (2) (2 * t + t ^ 2)) (lch (2 * t) (2 * t) (2))
    (bch_nonneg (2 * t) (2 * t) (2) (2 * t + t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (2 * t) (2 * t) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_ttt11t t ht) s

/-- Chain ttttt1: X = (1 + t), Y = (2 * t), Z = (2 * t), d = (t + 2 * t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_ttttt1 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (2 * t) (2 * t) (h + 1) ≤ bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) h * bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) 0 * bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) (0 + 1) - lch (1 + t) (2 * t) (2 * t) (0 + 1)
        = 2 * t ^ 1 + 6 * t ^ 2 + 10 * t ^ 3 + 4 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) (j + 1) * bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) (j + 1 + 1) - lch (1 + t) (2 * t) (2 * t) (j + 1 + 1)
        = 12 + 52 * t ^ 1 + 62 * t ^ 2 + 26 * t ^ 3 + 4 * t ^ 4 + 36 * (j : ℝ) ^ 1 + 105 * ((j : ℝ) ^ 1 * t ^ 1) + 81 * ((j : ℝ) ^ 1 * t ^ 2) + 16 * ((j : ℝ) ^ 1 * t ^ 3) + 39 * (j : ℝ) ^ 2 + 70 * ((j : ℝ) ^ 2 * t ^ 1) + 25 * ((j : ℝ) ^ 2 * t ^ 2) + 18 * (j : ℝ) ^ 3 + 15 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain ttttt1: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_ttttt1 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2)) (lch (1 + t) (2 * t) (2 * t)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2)) (lch (1 + t) (2 * t) (2 * t)) s 0 * P (bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2)) (lch (1 + t) (2 * t) (2 * t)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2)) (lch (1 + t) (2 * t) (2 * t))
    (bch_nonneg (1 + t) (2 * t) (2 * t) (t + 2 * t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (2 * t) (2 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_ttttt1 t ht) s

/-- Chain t11111: X = (1 + t), Y = (2), Z = (2), d = (2 + t). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_t11111 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (2) (2) (h + 1) ≤ bch (1 + t) (2) (2) (2 + t) h * bch (1 + t) (2) (2) (2 + t) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (2) (2) (2 + t) 0 * bch (1 + t) (2) (2) (2 + t) (0 + 1) - lch (1 + t) (2) (2) (0 + 1)
        = 12 + 8 * t ^ 1 + 2 * t ^ 2 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (2) (2) (2 + t) (j + 1) * bch (1 + t) (2) (2) (2 + t) (j + 1 + 1) - lch (1 + t) (2) (2) (j + 1 + 1)
        = 108 + 42 * t ^ 1 + 6 * t ^ 2 + 180 * (j : ℝ) ^ 1 + 53 * ((j : ℝ) ^ 1 * t ^ 1) + 5 * ((j : ℝ) ^ 1 * t ^ 2) + 111 * (j : ℝ) ^ 2 + 22 * ((j : ℝ) ^ 2 * t ^ 1) + 1 * ((j : ℝ) ^ 2 * t ^ 2) + 30 * (j : ℝ) ^ 3 + 3 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain t11111: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_t11111 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (2) (2) (2 + t)) (lch (1 + t) (2) (2)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (2) (2) (2 + t)) (lch (1 + t) (2) (2)) s 0 * P (bch (1 + t) (2) (2) (2 + t)) (lch (1 + t) (2) (2)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (2) (2) (2 + t)) (lch (1 + t) (2) (2))
    (bch_nonneg (1 + t) (2) (2) (2 + t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (2) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_t11111 t ht) s

/-- Chain tt1111: X = (1 + t), Y = (1 + t), Z = (2), d = (1 + 2 * t). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_tt1111 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (1 + t) (2) (h + 1) ≤ bch (1 + t) (1 + t) (2) (1 + 2 * t) h * bch (1 + t) (1 + t) (2) (1 + 2 * t) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (1 + t) (2) (1 + 2 * t) 0 * bch (1 + t) (1 + t) (2) (1 + 2 * t) (0 + 1) - lch (1 + t) (1 + t) (2) (0 + 1)
        = 4 + 12 * t ^ 1 + 6 * t ^ 2 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (1 + t) (2) (1 + 2 * t) (j + 1) * bch (1 + t) (1 + t) (2) (1 + 2 * t) (j + 1 + 1) - lch (1 + t) (1 + t) (2) (j + 1 + 1)
        = 66 + 72 * t ^ 1 + 18 * t ^ 2 + 127 * (j : ℝ) ^ 1 + 96 * ((j : ℝ) ^ 1 * t ^ 1) + 15 * ((j : ℝ) ^ 1 * t ^ 2) + 89 * (j : ℝ) ^ 2 + 42 * ((j : ℝ) ^ 2 * t ^ 1) + 3 * ((j : ℝ) ^ 2 * t ^ 2) + 27 * (j : ℝ) ^ 3 + 6 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain tt1111: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_tt1111 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (1 + t) (2) (1 + 2 * t)) (lch (1 + t) (1 + t) (2)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (1 + t) (2) (1 + 2 * t)) (lch (1 + t) (1 + t) (2)) s 0 * P (bch (1 + t) (1 + t) (2) (1 + 2 * t)) (lch (1 + t) (1 + t) (2)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (1 + t) (2) (1 + 2 * t)) (lch (1 + t) (1 + t) (2))
    (bch_nonneg (1 + t) (1 + t) (2) (1 + 2 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (1 + t) (2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_tt1111 t ht) s

/-- Chain tt1t11: X = (1 + t), Y = (1 + t), Z = (1 + t), d = (1 + t + t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_tt1t11 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (1 + t) (1 + t) (h + 1) ≤ bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) h * bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) 0 * bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) (0 + 1) - lch (1 + t) (1 + t) (1 + t) (0 + 1)
        = 4 + 6 * t ^ 1 + 7 * t ^ 2 + 4 * t ^ 3 + 1 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) (j + 1) * bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) (j + 1 + 1) - lch (1 + t) (1 + t) (1 + t) (j + 1 + 1)
        = 49 + 63 * t ^ 1 + 34 * t ^ 2 + 9 * t ^ 3 + 1 * t ^ 4 + 96 * (j : ℝ) ^ 1 + 100 * ((j : ℝ) ^ 1 * t ^ 1) + 37 * ((j : ℝ) ^ 1 * t ^ 2) + 5 * ((j : ℝ) ^ 1 * t ^ 3) + 72 * (j : ℝ) ^ 2 + 52 * ((j : ℝ) ^ 2 * t ^ 1) + 10 * ((j : ℝ) ^ 2 * t ^ 2) + 24 * (j : ℝ) ^ 3 + 9 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain tt1t11: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_tt1t11 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2)) (lch (1 + t) (1 + t) (1 + t)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2)) (lch (1 + t) (1 + t) (1 + t)) s 0 * P (bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2)) (lch (1 + t) (1 + t) (1 + t)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2)) (lch (1 + t) (1 + t) (1 + t))
    (bch_nonneg (1 + t) (1 + t) (1 + t) (1 + t + t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (1 + t) (1 + t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_tt1t11 t ht) s

/-- Chain tttt11: X = (1 + t), Y = (2 * t), Z = (1 + t), d = (2 * t + t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_tttt11 (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (1 + t) (2 * t) (1 + t) (h + 1) ≤ bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) h * bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) 0 * bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) (0 + 1) - lch (1 + t) (2 * t) (1 + t) (0 + 1)
        = 4 * t ^ 1 + 11 * t ^ 2 + 6 * t ^ 3 + 1 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) (j + 1) * bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) (j + 1 + 1) - lch (1 + t) (2 * t) (1 + t) (j + 1 + 1)
        = 22 + 66 * t ^ 1 + 55 * t ^ 2 + 12 * t ^ 3 + 1 * t ^ 4 + 57 * (j : ℝ) ^ 1 + 116 * ((j : ℝ) ^ 1 * t ^ 1) + 59 * ((j : ℝ) ^ 1 * t ^ 2) + 6 * ((j : ℝ) ^ 1 * t ^ 3) + 53 * (j : ℝ) ^ 2 + 66 * ((j : ℝ) ^ 2 * t ^ 1) + 15 * ((j : ℝ) ^ 2 * t ^ 2) + 21 * (j : ℝ) ^ 3 + 12 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain tttt11: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_tttt11 (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2)) (lch (1 + t) (2 * t) (1 + t)) (s + 1) 0 ^ 2 ≤ P (bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2)) (lch (1 + t) (2 * t) (1 + t)) s 0 * P (bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2)) (lch (1 + t) (2 * t) (1 + t)) (s + 2) 0 :=
  log_convex_paths (bch (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2)) (lch (1 + t) (2 * t) (1 + t))
    (bch_nonneg (1 + t) (2 * t) (1 + t) (2 * t + t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (1 + t) (2 * t) (1 + t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_tttt11 t ht) s

/-- Chain tttttt: X = (2 * t), Y = (2 * t), Z = (2 * t), d = (3 * t ^ 2). The corner minor b_h b_(h+1) - lam_(h+1) is written out as
a polynomial with every coefficient >= 0: in t at h = 0, in j and t at h = j + 1 (computed by gen_cut.py). -/
theorem corner_tttttt (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    lch (2 * t) (2 * t) (2 * t) (h + 1) ≤ bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) h * bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) (h + 1) := by
  rw [← sub_nonneg]
  cases h with
  | zero =>
    have e : bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) 0 * bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) (0 + 1) - lch (2 * t) (2 * t) (2 * t) (0 + 1)
        = 3 * t ^ 2 + 10 * t ^ 3 + 9 * t ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      | nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
  | succ j =>
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have e : bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) (j + 1) * bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2) (j + 1 + 1) - lch (2 * t) (2 * t) (2 * t) (j + 1 + 1)
        = 4 + 36 * t ^ 1 + 69 * t ^ 2 + 38 * t ^ 3 + 9 * t ^ 4 + 18 * (j : ℝ) ^ 1 + 90 * ((j : ℝ) ^ 1 * t ^ 1) + 102 * ((j : ℝ) ^ 1 * t ^ 2) + 28 * ((j : ℝ) ^ 1 * t ^ 3) + 26 * (j : ℝ) ^ 2 + 72 * ((j : ℝ) ^ 2 * t ^ 1) + 36 * ((j : ℝ) ^ 2 * t ^ 2) + 15 * (j : ℝ) ^ 3 + 18 * ((j : ℝ) ^ 3 * t ^ 1) + 3 * (j : ℝ) ^ 4 := by
      unfold bch lch
      push_cast
      ring
    rw [e]
    first
      | linarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]
      | nlinarith [pow_nonneg ht 1, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg hj 1, mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 2), mul_nonneg (pow_nonneg hj 1) (pow_nonneg ht 3), pow_nonneg hj 2, mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 1), mul_nonneg (pow_nonneg hj 2) (pow_nonneg ht 2), pow_nonneg hj 3, mul_nonneg (pow_nonneg hj 3) (pow_nonneg ht 1), pow_nonneg hj 4]

/-- Chain tttttt: m_(s+1)^2 <= m_s m_(s+2) for every s and every t >= 0. -/
theorem log_convex_tttttt (t : ℝ) (ht : 0 ≤ t) (s : ℕ) :
    P (bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2)) (lch (2 * t) (2 * t) (2 * t)) (s + 1) 0 ^ 2 ≤ P (bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2)) (lch (2 * t) (2 * t) (2 * t)) s 0 * P (bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2)) (lch (2 * t) (2 * t) (2 * t)) (s + 2) 0 :=
  log_convex_paths (bch (2 * t) (2 * t) (2 * t) (3 * t ^ 2)) (lch (2 * t) (2 * t) (2 * t))
    (bch_nonneg (2 * t) (2 * t) (2 * t) (3 * t ^ 2) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (lch_nonneg (2 * t) (2 * t) (2 * t) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]) (by nlinarith [sq_nonneg t, ht]))
    (corner_tttttt t ht) s

/-! ### Known answers and the tests that must fail -/

/-- Known answer (Chapter 48): t1t1t1 at t = 0 has moments 1, 0, 1, 4, 33, 392. -/
theorem known_t1t1t1_at_zero :
    P (bch 1 1 1 0) (lch 1 1 1) 0 0 = 1 ∧ P (bch 1 1 1 0) (lch 1 1 1) 1 0 = 0 ∧
    P (bch 1 1 1 0) (lch 1 1 1) 2 0 = 1 ∧ P (bch 1 1 1 0) (lch 1 1 1) 3 0 = 4 ∧
    P (bch 1 1 1 0) (lch 1 1 1) 4 0 = 33 ∧ P (bch 1 1 1 0) (lch 1 1 1) 5 0 = 392 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P, bch, lch]

/-- Known answer: at t = 1 every chain is (2, 2, 2, 3), and its moments are the Genocchi numbers 1, 3, 17, 155, 2073. -/
theorem known_genocchi :
    P (bch 2 2 2 3) (lch 2 2 2) 1 0 = 3 ∧ P (bch 2 2 2 3) (lch 2 2 2) 2 0 = 17 ∧
    P (bch 2 2 2 3) (lch 2 2 2) 3 0 = 155 ∧ P (bch 2 2 2 3) (lch 2 2 2) 4 0 = 2073 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [P, bch, lch]

/-- Must fail: for t1t1t1 at t = 1/100 the corner minor of T is negative (lam_1 = 1.030301 > b_0 b_1 = 0.1218). -/
theorem corner_fails_t1t1t1 :
    ¬ (lch (101 / 100) (101 / 100) (101 / 100) (0 + 1)
        ≤ bch (101 / 100) (101 / 100) (101 / 100) (3 / 100) 0 * bch (101 / 100) (101 / 100) (101 / 100) (3 / 100) (0 + 1)) := by
  unfold bch lch
  norm_num

/-- Must fail: and log-convexity itself fails there at n = 2 (D_2 = m_1 m_3 - m_2^2 < 0). -/
theorem log_convex_fails_t1t1t1 :
    P (bch (101 / 100) (101 / 100) (101 / 100) (3 / 100)) (lch (101 / 100) (101 / 100) (101 / 100)) 1 0
      * P (bch (101 / 100) (101 / 100) (101 / 100) (3 / 100)) (lch (101 / 100) (101 / 100) (101 / 100)) 3 0
      < P (bch (101 / 100) (101 / 100) (101 / 100) (3 / 100)) (lch (101 / 100) (101 / 100) (101 / 100)) 2 0 ^ 2 := by
  norm_num [P, bch, lch]

end

end P3K3

/-! ## Kit 4: the thirteenth chain, t1t1t1 -/

namespace P3K4

open Matrix P3K2 P3K3 BigOperators

noncomputable section

/-- The 2 x 2 minor of the path table on rows i, i + 1 and columns k, l: s_i(kl) in Chapter 48. -/
def sP (b lam : ℕ → ℝ) (i k l : ℕ) : ℝ := P b lam i k * P b lam (i + 1) l - P b lam i l * P b lam (i + 1) k

theorem sP_self (b lam : ℕ → ℝ) (i k : ℕ) : sP b lam i k k = 0 := by
  unfold sP
  ring

theorem sP_swap (b lam : ℕ → ℝ) (i k l : ℕ) : sP b lam i k l = - sP b lam i l k := by
  unfold sP
  ring

theorem Prow0 (b lam : ℕ → ℝ) (n : ℕ) : P b lam (n + 1) 0 = P b lam n 0 * b 0 + P b lam n 1 * lam 1 := by
  first
    | (simp [P]; done)
    | (simp [P]; ring1)

theorem Prow1 (b lam : ℕ → ℝ) (n : ℕ) :
    P b lam (n + 1) 1 = P b lam n 0 + P b lam n 1 * b 1 + P b lam n 2 * lam 2 := by
  first
    | (simp [P]; done)
    | (simp [P]; ring1)

theorem Prow2 (b lam : ℕ → ℝ) (n : ℕ) :
    P b lam (n + 1) 2 = P b lam n 1 + P b lam n 2 * b 2 + P b lam n 3 * lam 3 := by
  first
    | (simp [P]; done)
    | (simp [P]; ring1)

theorem Prow3 (b lam : ℕ → ℝ) (n : ℕ) :
    P b lam (n + 1) 3 = P b lam n 2 + P b lam n 3 * b 3 + P b lam n 4 * lam 4 := by
  first
    | (simp [P]; done)
    | (simp [P]; ring1)

/-- Moving one row down, the corner column pair: s_(i+1)(01) = (b0 b1 - lam1) s_i(01) + b0 lam2 s_i(02) + lam1 lam2 s_i(12). -/
theorem s01_step (b lam : ℕ → ℝ) (i : ℕ) :
    sP b lam (i + 1) 0 1 = (b 0 * b 1 - lam 1) * sP b lam i 0 1 + b 0 * lam 2 * sP b lam i 0 2
      + lam 1 * lam 2 * sP b lam i 1 2 := by
  unfold sP
  simp only [Prow0, Prow1, Prow2, Prow3]
  ring

/-- Moving one row down, the column pair 12. -/
theorem s12_step (b lam : ℕ → ℝ) (i : ℕ) :
    sP b lam (i + 1) 1 2 = sP b lam i 0 1 + b 2 * sP b lam i 0 2 + lam 3 * sP b lam i 0 3
      + (b 1 * b 2 - lam 2) * sP b lam i 1 2 + b 1 * lam 3 * sP b lam i 1 3 + lam 2 * lam 3 * sP b lam i 2 3 := by
  unfold sP
  simp only [Prow0, Prow1, Prow2, Prow3]
  ring

/-- The induction step of Chapter 48 as plain algebra (kit 1b's `induction_step`, over ℝ). -/
theorem induction_step (b0 b1 b2 l1 l2 l3 s01 s02 s03 s12 s13 s23 : ℝ)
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

theorem Jn_nonneg (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h) (a c : ℕ) : 0 ≤ Jn b lam a c := by
  unfold Jn
  have t1 : 0 ≤ (if a = c then b c else 0) := by
    split_ifs
    · exact hb c
    · exact le_refl 0
  have t2 : (0 : ℝ) ≤ (if a + 1 = c then 1 else 0) := by
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  have t3 : 0 ≤ (if a = c + 1 then lam a else 0) := by
    split_ifs
    · exact hl a
    · exact le_refl 0
  linarith

/-- In a tridiagonal matrix with entries >= 0, every 2 x 2 minor with rows a < a' and columns c < c' is >= 0, except
possibly the corner on rows and columns {0, 1}, as soon as the corner minors from h = 1 on are >= 0. -/
theorem Jn_minor_one_corner (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc1 : ∀ h, lam (h + 1 + 1) ≤ b (h + 1) * b (h + 1 + 1)) (a a' c c' : ℕ) (ha : a < a') (hcc : c < c')
    (hnot : ¬ (a = 0 ∧ a' = 1 ∧ c = 0 ∧ c' = 1)) :
    Jn b lam a c' * Jn b lam a' c ≤ Jn b lam a c * Jn b lam a' c' := by
  by_cases hcase : a' = a + 1 ∧ c = a ∧ c' = a + 1
  · obtain ⟨h1, h2, h3⟩ := hcase
    rw [h1, h2, h3]
    obtain ⟨h, rfl⟩ : ∃ h, a = h + 1 := ⟨a - 1, by omega⟩
    rw [Jn_up, Jn_down, Jn_diag, Jn_diag, one_mul]
    exact hc1 h
  · have hz : Jn b lam a c' * Jn b lam a' c = 0 := by
      by_contra hne
      have s1 := Jn_support b lam a c' (left_ne_zero_of_mul hne)
      have s2 := Jn_support b lam a' c (right_ne_zero_of_mul hne)
      exact hcase (by omega)
    rw [hz]
    exact mul_nonneg (Jn_nonneg b lam hb hl a c) (Jn_nonneg b lam hb hl a' c')

theorem JT_minor_nonneg (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc1 : ∀ h, lam (h + 1 + 1) ≤ b (h + 1) * b (h + 1 + 1)) (N : ℕ) (p q k l : Fin (N + 1))
    (hpq : p < q) (hkl : k < l) (hnot : ¬ (p.val = 0 ∧ q.val = 1 ∧ k.val = 0 ∧ l.val = 1)) :
    0 ≤ minor2 (JT N b lam) p q k l := by
  have h := Jn_minor_one_corner b lam hb hl hc1 p.val q.val k.val l.val hpq hkl hnot
  show 0 ≤ Jn b lam p.val k.val * Jn b lam q.val l.val - Jn b lam p.val l.val * Jn b lam q.val k.val
  linarith

/-- One row of the path table times the production matrix is the next row (the cut at N is never reached). -/
theorem row_step (b lam : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N) (k : Fin (N + 1)) :
    ∑ p : Fin (N + 1), P b lam n p.val * JT N b lam p k = P b lam (n + 1) k.val := by
  show ∑ p : Fin (N + 1), P b lam n p.val * Jn b lam p.val k.val = _
  rw [show (∑ p : Fin (N + 1), P b lam n p.val * Jn b lam p.val k.val)
      = ∑ p ∈ Finset.range (N + 1), P b lam n p * Jn b lam p k.val
      from Fin.sum_univ_eq_sum_range (fun p => P b lam n p * Jn b lam p k.val) (N + 1)]
  rw [sum_Jn b lam (P b lam n) (N + 1) k.val k.isLt (P_above b lam n (N + 1) (by omega))]
  first
    | rfl
    | simp only [P]

/-- Rows i and i + 1 of the path table, cut to columns 0 .. N. -/
def Arow (b lam : ℕ → ℝ) (N i : ℕ) : Matrix (Fin 2) (Fin (N + 1)) ℝ :=
  Matrix.of ![fun k => P b lam i k.val, fun k => P b lam (i + 1) k.val]

theorem Arow_mul0 (b lam : ℕ → ℝ) (N i : ℕ) (hi : i + 1 ≤ N) (k : Fin (N + 1)) :
    (Arow b lam N i * JT N b lam) 0 k = P b lam (i + 1) k.val := by
  rw [Matrix.mul_apply]
  first
    | exact row_step b lam N i (by omega) k
    | (simp only [Arow, Matrix.of_apply, Matrix.cons_val_zero]; exact row_step b lam N i (by omega) k)

theorem Arow_mul1 (b lam : ℕ → ℝ) (N i : ℕ) (hi : i + 1 ≤ N) (k : Fin (N + 1)) :
    (Arow b lam N i * JT N b lam) 1 k = P b lam (i + 1 + 1) k.val := by
  rw [Matrix.mul_apply]
  first
    | exact row_step b lam N (i + 1) hi k
    | (simp only [Arow, Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]; exact row_step b lam N (i + 1) hi k)

/-- The step for every column pair other than the corner: Cauchy-Binet with the production matrix. -/
theorem s_step (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc1 : ∀ h, lam (h + 1 + 1) ≤ b (h + 1) * b (h + 1 + 1)) (i : ℕ)
    (hs : ∀ p q, p < q → 0 ≤ sP b lam i p q) (k l : ℕ) (hkl : k < l) (hnot : ¬ (k = 0 ∧ l = 1)) :
    0 ≤ sP b lam (i + 1) k l := by
  have hk : k < i + l + 2 + 1 := by omega
  have hl' : l < i + l + 2 + 1 := by omega
  have hA := two_mul_minor2_mul (Arow b lam (i + l + 2) i) (JT (i + l + 2) b lam) 0 1
    (⟨k, hk⟩ : Fin (i + l + 2 + 1)) ⟨l, hl'⟩
  have hL : minor2 (Arow b lam (i + l + 2) i * JT (i + l + 2) b lam) 0 1 ⟨k, hk⟩ ⟨l, hl'⟩
      = sP b lam (i + 1) k l := by
    unfold minor2
    rw [Arow_mul0 b lam (i + l + 2) i (by omega) ⟨k, hk⟩, Arow_mul0 b lam (i + l + 2) i (by omega) ⟨l, hl'⟩,
      Arow_mul1 b lam (i + l + 2) i (by omega) ⟨k, hk⟩, Arow_mul1 b lam (i + l + 2) i (by omega) ⟨l, hl'⟩]
    rfl
  have hR : 0 ≤ ∑ p, ∑ q, minor2 (Arow b lam (i + l + 2) i) 0 1 p q
      * minor2 (JT (i + l + 2) b lam) p q ⟨k, hk⟩ ⟨l, hl'⟩ := by
    apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro q _
    have hnot' : ∀ p' q' : Fin (i + l + 2 + 1),
        ¬ (p'.val = 0 ∧ q'.val = 1 ∧ (⟨k, hk⟩ : Fin (i + l + 2 + 1)).val = 0
          ∧ (⟨l, hl'⟩ : Fin (i + l + 2 + 1)).val = 1) :=
      fun p' q' h => hnot ⟨h.2.2.1, h.2.2.2⟩
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · exact mul_nonneg (hs p.val q.val hpq)
        (JT_minor_nonneg b lam hb hl hc1 (i + l + 2) p q ⟨k, hk⟩ ⟨l, hl'⟩ hpq hkl (hnot' p q))
    · subst hpq
      simp [minor2]
    · have h1 : minor2 (Arow b lam (i + l + 2) i) 0 1 p q = - minor2 (Arow b lam (i + l + 2) i) 0 1 q p := by
        unfold minor2
        ring
      have h2 : minor2 (JT (i + l + 2) b lam) p q ⟨k, hk⟩ ⟨l, hl'⟩
          = - minor2 (JT (i + l + 2) b lam) q p ⟨k, hk⟩ ⟨l, hl'⟩ := by
        unfold minor2
        ring
      rw [h1, h2, neg_mul_neg]
      exact mul_nonneg (hs q.val p.val hpq)
        (JT_minor_nonneg b lam hb hl hc1 (i + l + 2) q p ⟨k, hk⟩ ⟨l, hl'⟩ hpq hkl (hnot' q p))
  rw [hL] at hA
  linarith

/-- Rows i0, i0 + 1, ...: all row minors stay >= 0 and the invariant q s(01) <= lam1 lam2 s(12) is kept. -/
theorem one_corner_rows (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc1 : ∀ h, lam (h + 1 + 1) ≤ b (h + 1) * b (h + 1 + 1))
    (hC3 : (lam 1 - b 0 * b 1) * b 0 ≤ lam 1 * b 2) (hC4 : lam 1 - b 0 * b 1 ≤ b 1 * b 2 - lam 2) (i0 : ℕ)
    (hbase : ∀ p q, p < q → 0 ≤ sP b lam i0 p q)
    (hinv : (lam 1 - b 0 * b 1) * sP b lam i0 0 1 ≤ lam 1 * lam 2 * sP b lam i0 1 2) :
    ∀ d, (∀ p q, p < q → 0 ≤ sP b lam (i0 + d) p q) ∧
      (lam 1 - b 0 * b 1) * sP b lam (i0 + d) 0 1 ≤ lam 1 * lam 2 * sP b lam (i0 + d) 1 2 := by
  intro d
  induction d with
  | zero => exact ⟨hbase, hinv⟩
  | succ d ih =>
    obtain ⟨hs, hI⟩ := ih
    have hc0 : lam 2 ≤ b 1 * b 2 := by simpa using hc1 0
    have key := induction_step (b 0) (b 1) (b 2) (lam 1) (lam 2) (lam 3)
      (sP b lam (i0 + d) 0 1) (sP b lam (i0 + d) 0 2) (sP b lam (i0 + d) 0 3)
      (sP b lam (i0 + d) 1 2) (sP b lam (i0 + d) 1 3) (sP b lam (i0 + d) 2 3)
      (hb 0) (hb 1) (hb 2) (hl 1) (hl 2) (hl 3)
      (hs 0 1 (by norm_num)) (hs 0 2 (by norm_num)) (hs 0 3 (by norm_num))
      (hs 1 2 (by norm_num)) (hs 1 3 (by norm_num)) (hs 2 3 (by norm_num))
      (sub_nonneg.mpr hc0) hC3 hC4 hI
    have e01 := s01_step b lam (i0 + d)
    have e12 := s12_step b lam (i0 + d)
    rw [show i0 + (d + 1) = i0 + d + 1 by omega]
    refine ⟨fun p q hpq => ?_, ?_⟩
    · by_cases h01 : p = 0 ∧ q = 1
      · obtain ⟨rfl, rfl⟩ := h01
        rw [e01]
        linarith [key.1]
      · exact s_step b lam hb hl hc1 (i0 + d) hs p q hpq h01
    · rw [e01, e12]
      linarith [key.2]

theorem sP_prod_nonneg (b lam : ℕ → ℝ) (i j : ℕ) (hi : ∀ p q, p < q → 0 ≤ sP b lam i p q)
    (hj : ∀ p q, p < q → 0 ≤ sP b lam j p q) : ∀ p q, 0 ≤ sP b lam i p q * sP b lam j p q := by
  intro p q
  rcases lt_trichotomy p q with h | h | h
  · exact mul_nonneg (hi p q h) (hj p q h)
  · subst h
    rw [sP_self, zero_mul]
  · rw [sP_swap b lam i p q, sP_swap b lam j p q, neg_mul_neg]
    exact mul_nonneg (hi q p h) (hj q p h)

/-- A 2 x 2 minor of A D B^T, by Cauchy-Binet, is a sum of D_p D_q times products of row minors. -/
theorem minor_cut_nonneg {n : ℕ} (A B : Matrix (Fin 2) (Fin n) ℝ) (D : Fin n → ℝ) (hD : ∀ k, 0 ≤ D k)
    (hAB : ∀ p q, 0 ≤ minor2 A 0 1 p q * minor2 B 0 1 p q) :
    0 ≤ minor2 (A * diagonal D * Bᵀ) 0 1 0 1 := by
  have h := two_mul_minor2_mul (A * diagonal D) Bᵀ 0 1 0 1
  have hs : 0 ≤ ∑ p, ∑ q, minor2 (A * diagonal D) 0 1 p q * minor2 Bᵀ p q 0 1 := by
    apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro q _
    have e1 : minor2 (A * diagonal D) 0 1 p q = D p * D q * minor2 A 0 1 p q := by
      simp only [minor2, Matrix.mul_diagonal]
      ring
    have e2 : minor2 Bᵀ p q 0 1 = minor2 B 0 1 p q := by
      simp only [minor2, Matrix.transpose_apply]
      ring
    rw [e1, e2]
    have hp := mul_nonneg (mul_nonneg (hD p) (hD q)) (hAB p q)
    calc (0 : ℝ) ≤ D p * D q * (minor2 A 0 1 p q * minor2 B 0 1 p q) := hp
      _ = D p * D q * minor2 A 0 1 p q * minor2 B 0 1 p q := by ring
  linarith

theorem cut_entry (b lam : ℕ → ℝ) (N i j : ℕ) (h : i + j ≤ N) :
    ∑ k : Fin (N + 1), P b lam i k.val * Dv N lam k * P b lam j k.val = P b lam (i + j) 0 := by
  have e0 : (JT N b lam ^ (i + j)) 0 0 = P b lam (i + j) 0 := J_pow_row N b lam (i + j) h 0
  rw [← e0, moment_cut]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [J_pow_row N b lam i (by omega) k, J_pow_row N b lam j (by omega) k]
  rfl

/-- The Hankel minor m_(i+j) m_(i+j+2) - m_(i+j+1)^2 is >= 0 when the row minors of rows i, i+1 and of rows j, j+1
have the same sign column pair by column pair. -/
theorem hankel_minor (b lam : ℕ → ℝ) (hl : ∀ h, 0 ≤ lam h) (i j : ℕ)
    (hAB : ∀ p q : ℕ, 0 ≤ sP b lam i p q * sP b lam j p q) :
    P b lam (i + j + 1) 0 ^ 2 ≤ P b lam (i + j) 0 * P b lam (i + j + 2) 0 := by
  have hD : ∀ k, 0 ≤ Dv (i + j + 2) lam k := by
    intro k
    unfold Dv Dn
    exact Finset.prod_nonneg (fun h _ => hl (h + 1))
  have h := minor_cut_nonneg (Arow b lam (i + j + 2) i) (Arow b lam (i + j + 2) j) (Dv (i + j + 2) lam) hD
    (fun p q => hAB p.val q.val)
  have e00 : (Arow b lam (i + j + 2) i * diagonal (Dv (i + j + 2) lam) * (Arow b lam (i + j + 2) j)ᵀ) 0 0
      = P b lam (i + j) 0 := by
    rw [Matrix.mul_apply, ← cut_entry b lam (i + j + 2) i j (by omega)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rfl
  have e01 : (Arow b lam (i + j + 2) i * diagonal (Dv (i + j + 2) lam) * (Arow b lam (i + j + 2) j)ᵀ) 0 1
      = P b lam (i + (j + 1)) 0 := by
    rw [Matrix.mul_apply, ← cut_entry b lam (i + j + 2) i (j + 1) (by omega)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rfl
  have e10 : (Arow b lam (i + j + 2) i * diagonal (Dv (i + j + 2) lam) * (Arow b lam (i + j + 2) j)ᵀ) 1 0
      = P b lam (i + 1 + j) 0 := by
    rw [Matrix.mul_apply, ← cut_entry b lam (i + j + 2) (i + 1) j (by omega)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rfl
  have e11 : (Arow b lam (i + j + 2) i * diagonal (Dv (i + j + 2) lam) * (Arow b lam (i + j + 2) j)ᵀ) 1 1
      = P b lam (i + 1 + (j + 1)) 0 := by
    rw [Matrix.mul_apply, ← cut_entry b lam (i + j + 2) (i + 1) (j + 1) (by omega)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rfl
  unfold minor2 at h
  rw [e00, e01, e10, e11] at h
  rw [show i + 1 + (j + 1) = i + j + 2 by omega, show i + (j + 1) = i + j + 1 by omega,
    show i + 1 + j = i + j + 1 by omega] at h
  nlinarith [h]

/-- Theorem: a chain whose production matrix has one bad corner, under (C2)-(C4), a good row 2 and D_4 >= 0,
is log-convex at every s except s = 1. -/
theorem log_convex_one_corner (b lam : ℕ → ℝ) (hb : ∀ h, 0 ≤ b h) (hl : ∀ h, 0 ≤ lam h)
    (hc1 : ∀ h, lam (h + 1 + 1) ≤ b (h + 1) * b (h + 1 + 1))
    (hC3 : (lam 1 - b 0 * b 1) * b 0 ≤ lam 1 * b 2) (hC4 : lam 1 - b 0 * b 1 ≤ b 1 * b 2 - lam 2)
    (hbase : ∀ p q, p < q → 0 ≤ sP b lam 2 p q)
    (hinv : (lam 1 - b 0 * b 1) * sP b lam 2 0 1 ≤ lam 1 * lam 2 * sP b lam 2 1 2)
    (hD4 : P b lam 4 0 ^ 2 ≤ P b lam 3 0 * P b lam 5 0) (s : ℕ) (hs : s ≠ 1) :
    P b lam (s + 1) 0 ^ 2 ≤ P b lam s 0 * P b lam (s + 2) 0 := by
  have rows := one_corner_rows b lam hb hl hc1 hC3 hC4 2 hbase hinv
  rcases Nat.lt_or_ge s 4 with hlt | hge
  · interval_cases s
    all_goals first
      | exact absurd rfl hs
      | exact hD4
      | (simpa using hD4)
      | (simpa using hankel_minor b lam hl 0 0 (fun p q => mul_self_nonneg _))
      | (simpa using hankel_minor b lam hl 1 1 (fun p q => mul_self_nonneg _))
  · obtain ⟨j, rfl⟩ : ∃ j, s = 2 + (2 + j) := ⟨s - 4, by omega⟩
    exact hankel_minor b lam hl 2 (2 + j) (sP_prod_nonneg b lam 2 (2 + j) hbase (rows j).1)

/-! ### t1t1t1: X = Y = Z = 1 + t, d = 3t, on 0 <= t <= 1/2 -/

def bT (t : ℝ) : ℕ → ℝ := bch (1 + t) (1 + t) (1 + t) (3 * t)

def lT (t : ℝ) : ℕ → ℝ := lch (1 + t) (1 + t) (1 + t)

/-- (C2) for t1t1t1: the corner minors from h = 1 on are >= 0 (kit 1b's C2, every h). -/
theorem C2_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) (h : ℕ) :
    lT t (h + 1 + 1) ≤ bT t (h + 1) * bT t (h + 1 + 1) := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have e : bT t (h + 1) * bT t (h + 1 + 1) - lT t (h + 1 + 1) = 32 + 84 * t ^ 1 + 42 * t ^ 2 - 2 * t ^ 3 + 80 * (h : ℝ) ^ 1 + 126 * ((h : ℝ) ^ 1 * t ^ 1) + 33 * ((h : ℝ) ^ 1 * t ^ 2) - 1 * ((h : ℝ) ^ 1 * t ^ 3) + 68 * (h : ℝ) ^ 2 + 60 * ((h : ℝ) ^ 2 * t ^ 1) + 6 * ((h : ℝ) ^ 2 * t ^ 2) + 24 * (h : ℝ) ^ 3 + 9 * ((h : ℝ) ^ 3 * t ^ 1) + 3 * (h : ℝ) ^ 4 := by
    unfold bT lT bch lch
    push_cast
    ring
  rw [← sub_nonneg, e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 3)) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 1) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 2) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 3) (pow_nonneg ht 3)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 0), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 0)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 1), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 1)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 2), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 2)) hu, mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 3), mul_nonneg (mul_nonneg (pow_nonneg hh 4) (pow_nonneg ht 3)) hu]

theorem C3_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    (lT t 1 - bT t 0 * bT t 1) * bT t 0 ≤ lT t 1 * bT t 2 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : lT t 1 * bT t 2 - (lT t 1 - bT t 0 * bT t 1) * bT t 0 = 12 + 42 * t ^ 1 + 90 * t ^ 2 + 84 * t ^ 3 + 6 * t ^ 4 := by
    first
      | (unfold bT lT bch lch; push_cast; ring1)
      | (simp [bT, lT, bch, lch]; done)
      | (simp [bT, lT, bch, lch]; ring_nf; done)
      | (simp [bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  first
    | (rw [← sub_nonneg, e]; linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu])
    | (rw [← sub_nonneg, e]; nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu])

theorem C4_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    lT t 1 - bT t 0 * bT t 1 ≤ bT t 1 * bT t 2 - lT t 2 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : bT t 1 * bT t 2 - lT t 2 - (lT t 1 - bT t 0 * bT t 1) = 31 + 93 * t ^ 1 + 57 * t ^ 2 - 3 * t ^ 3 := by
    first
      | (unfold bT lT bch lch; push_cast; ring1)
      | (simp [bT, lT, bch, lch]; done)
      | (simp [bT, lT, bch, lch]; ring_nf; done)
      | (simp [bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  first
    | (rw [← sub_nonneg, e]; linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu])
    | (rw [← sub_nonneg, e]; nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu])

theorem s2_01_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 0 1 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 0 1 = 17 + 54 * t ^ 1 + 327 * t ^ 2 + 614 * t ^ 3 + 381 * t ^ 4 + 6 * t ^ 5 + 3 * t ^ 6 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu]

theorem s2_02_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 0 2 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 0 2 = 12 + 42 * t ^ 1 + 198 * t ^ 2 + 165 * t ^ 3 + 6 * t ^ 4 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu]

theorem s2_03_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 0 3 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 0 3 = 1 + 3 * t ^ 1 + 12 * t ^ 2 + 1 * t ^ 3 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu]

theorem s2_12_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 1 2 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 1 2 = 31 + 129 * t ^ 1 + 84 * t ^ 2 - 3 * t ^ 3 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu]

theorem s2_13_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 1 3 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 1 3 = 4 + 9 * t ^ 1 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu]

theorem s2_23_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : 0 ≤ sP (bT t) (lT t) 2 2 3 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : sP (bT t) (lT t) 2 2 3 = 1 := by
    first
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  rw [e]
  first
    | linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu]
    | nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu]

theorem I2_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    (lT t 1 - bT t 0 * bT t 1) * sP (bT t) (lT t) 2 0 1 ≤ lT t 1 * lT t 2 * sP (bT t) (lT t) 2 1 2 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : lT t 1 * lT t 2 * sP (bT t) (lT t) 2 1 2 - (lT t 1 - bT t 0 * bT t 1) * sP (bT t) (lT t) 2 0 1 = 479 + 4395 * t ^ 1 + 15138 * t ^ 2 + 30056 * t ^ 3 + 39168 * t ^ 4 + 31566 * t ^ 5 + 12702 * t ^ 6 + 1308 * t ^ 7 + 153 * t ^ 8 - 9 * t ^ 9 := by
    first
      | (unfold bT lT bch lch; push_cast; ring1)
      | (simp [sP, P, bT, lT, bch, lch]; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [sP, P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  first
    | (rw [← sub_nonneg, e]; linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu, pow_nonneg ht 7, mul_nonneg (pow_nonneg ht 7) hu, pow_nonneg ht 8, mul_nonneg (pow_nonneg ht 8) hu, pow_nonneg ht 9, mul_nonneg (pow_nonneg ht 9) hu])
    | (rw [← sub_nonneg, e]; nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu, pow_nonneg ht 7, mul_nonneg (pow_nonneg ht 7) hu, pow_nonneg ht 8, mul_nonneg (pow_nonneg ht 8) hu, pow_nonneg ht 9, mul_nonneg (pow_nonneg ht 9) hu])

theorem D4_t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    P (bT t) (lT t) 4 0 ^ 2 ≤ P (bT t) (lT t) 3 0 * P (bT t) (lT t) 5 0 := by
  have hu : 0 ≤ 1 - 2 * t := by linarith
  have e : P (bT t) (lT t) 3 0 * P (bT t) (lT t) 5 0 - P (bT t) (lT t) 4 0 ^ 2 = 479 + 6408 * t ^ 1 + 34368 * t ^ 2 + 112462 * t ^ 3 + 251001 * t ^ 4 + 386964 * t ^ 5 + 405404 * t ^ 6 + 279570 * t ^ 7 + 119631 * t ^ 8 + 28362 * t ^ 9 + 3054 * t ^ 10 + 162 * t ^ 11 - 9 * t ^ 12 := by
    first
      | (unfold bT lT bch lch; push_cast; ring1)
      | (simp [P, bT, lT, bch, lch]; done)
      | (simp [P, bT, lT, bch, lch]; ring_nf; done)
      | (simp [P, bT, lT, bch, lch]; ring1)
      | (norm_num [sP, P, bT, lT, bch, lch]; ring1)
  first
    | (rw [← sub_nonneg, e]; linarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu, pow_nonneg ht 7, mul_nonneg (pow_nonneg ht 7) hu, pow_nonneg ht 8, mul_nonneg (pow_nonneg ht 8) hu, pow_nonneg ht 9, mul_nonneg (pow_nonneg ht 9) hu, pow_nonneg ht 10, mul_nonneg (pow_nonneg ht 10) hu, pow_nonneg ht 11, mul_nonneg (pow_nonneg ht 11) hu, pow_nonneg ht 12, mul_nonneg (pow_nonneg ht 12) hu])
    | (rw [← sub_nonneg, e]; nlinarith [pow_nonneg ht 0, mul_nonneg (pow_nonneg ht 0) hu, pow_nonneg ht 1, mul_nonneg (pow_nonneg ht 1) hu, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hu, pow_nonneg ht 3, mul_nonneg (pow_nonneg ht 3) hu, pow_nonneg ht 4, mul_nonneg (pow_nonneg ht 4) hu, pow_nonneg ht 5, mul_nonneg (pow_nonneg ht 5) hu, pow_nonneg ht 6, mul_nonneg (pow_nonneg ht 6) hu, pow_nonneg ht 7, mul_nonneg (pow_nonneg ht 7) hu, pow_nonneg ht 8, mul_nonneg (pow_nonneg ht 8) hu, pow_nonneg ht 9, mul_nonneg (pow_nonneg ht 9) hu, pow_nonneg ht 10, mul_nonneg (pow_nonneg ht 10) hu, pow_nonneg ht 11, mul_nonneg (pow_nonneg ht 11) hu, pow_nonneg ht 12, mul_nonneg (pow_nonneg ht 12) hu])

theorem t1_base (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) : ∀ p q, p < q → 0 ≤ sP (bT t) (lT t) 2 p q := by
  intro p q hpq
  by_cases hq : q ≤ 3
  · interval_cases q <;> interval_cases p
    all_goals first
      | exact s2_01_t1 t ht ht2
      | exact s2_02_t1 t ht ht2
      | exact s2_03_t1 t ht ht2
      | exact s2_12_t1 t ht ht2
      | exact s2_13_t1 t ht ht2
      | exact s2_23_t1 t ht ht2
  · have h1 : P (bT t) (lT t) 2 q = 0 := P_above (bT t) (lT t) 2 q (by omega)
    have h2 : P (bT t) (lT t) 3 q = 0 := P_above (bT t) (lT t) 3 q (by omega)
    show 0 ≤ P (bT t) (lT t) 2 p * P (bT t) (lT t) 3 q - P (bT t) (lT t) 2 q * P (bT t) (lT t) 3 p
    rw [h1, h2]
    simp

/-- t1t1t1 on [0, 1/2]: m_(s+1)^2 <= m_s m_(s+2) for every s other than 1 (s = 1 fails at t = 1/100). -/
theorem log_convex_t1t1t1 (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2) (s : ℕ) (hs : s ≠ 1) :
    P (bT t) (lT t) (s + 1) 0 ^ 2 ≤ P (bT t) (lT t) s 0 * P (bT t) (lT t) (s + 2) 0 :=
  log_convex_one_corner (bT t) (lT t)
    (fun h => bch_nonneg (1 + t) (1 + t) (1 + t) (3 * t) (by linarith) (by linarith) (by linarith) (by linarith) h)
    (fun h => lch_nonneg (1 + t) (1 + t) (1 + t) (by linarith) (by linarith) (by linarith) h)
    (C2_t1 t ht ht2) (C3_t1 t ht ht2) (C4_t1 t ht ht2) (t1_base t ht ht2) (I2_t1 t ht ht2) (D4_t1 t ht ht2) s hs

/-- Must fail: at t = 1/100 the minor of rows 1, 2 on columns 0, 1 is b_0 b_1 - lam_1 < 0, so the induction
cannot start at row 1 (and kit 3's log_convex_fails_t1t1t1 shows s = 1 really fails). -/
theorem row1_fails_t1t1t1 : sP (bT (1 / 100)) (lT (1 / 100)) 1 0 1 < 0 := by
  norm_num [sP, P, bT, lT, bch, lch]

end

end P3K4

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
#print axioms P3K3.Dn_zero
#print axioms P3K3.Dn_succ
#print axioms P3K3.P_above
#print axioms P3K3.sum_Jn
#print axioms P3K3.J_pow_row
#print axioms P3K3.Jn_sym
#print axioms P3K3.J_sym
#print axioms P3K3.J_pow_sym
#print axioms P3K3.J_pow_col
#print axioms P3K3.moment_cut
#print axioms P3K3.path_cut
#print axioms P3K3.pow_entries_nonneg
#print axioms P3K3.Jn_diag
#print axioms P3K3.Jn_up
#print axioms P3K3.Jn_down
#print axioms P3K3.Jn_support
#print axioms P3K3.J_TP2
#print axioms P3K3.Srow_zero
#print axioms P3K3.Srow_succ
#print axioms P3K3.log_convex_truncated
#print axioms P3K3.log_convex_paths
#print axioms P3K3.bch_nonneg
#print axioms P3K3.lch_nonneg
#print axioms P3K3.corner_t1111t
#print axioms P3K3.log_convex_t1111t
#print axioms P3K3.corner_t11t11
#print axioms P3K3.log_convex_t11t11
#print axioms P3K3.corner_t1t11t
#print axioms P3K3.log_convex_t1t11t
#print axioms P3K3.corner_tt1tt1
#print axioms P3K3.log_convex_tt1tt1
#print axioms P3K3.corner_ttt111
#print axioms P3K3.log_convex_ttt111
#print axioms P3K3.corner_ttt11t
#print axioms P3K3.log_convex_ttt11t
#print axioms P3K3.corner_ttttt1
#print axioms P3K3.log_convex_ttttt1
#print axioms P3K3.corner_t11111
#print axioms P3K3.log_convex_t11111
#print axioms P3K3.corner_tt1111
#print axioms P3K3.log_convex_tt1111
#print axioms P3K3.corner_tt1t11
#print axioms P3K3.log_convex_tt1t11
#print axioms P3K3.corner_tttt11
#print axioms P3K3.log_convex_tttt11
#print axioms P3K3.corner_tttttt
#print axioms P3K3.log_convex_tttttt
#print axioms P3K3.known_t1t1t1_at_zero
#print axioms P3K3.known_genocchi
#print axioms P3K3.corner_fails_t1t1t1
#print axioms P3K3.log_convex_fails_t1t1t1
#print axioms P3K4.sP_self
#print axioms P3K4.sP_swap
#print axioms P3K4.Prow0
#print axioms P3K4.Prow1
#print axioms P3K4.Prow2
#print axioms P3K4.Prow3
#print axioms P3K4.s01_step
#print axioms P3K4.s12_step
#print axioms P3K4.induction_step
#print axioms P3K4.Jn_nonneg
#print axioms P3K4.Jn_minor_one_corner
#print axioms P3K4.JT_minor_nonneg
#print axioms P3K4.row_step
#print axioms P3K4.Arow_mul0
#print axioms P3K4.Arow_mul1
#print axioms P3K4.s_step
#print axioms P3K4.one_corner_rows
#print axioms P3K4.sP_prod_nonneg
#print axioms P3K4.minor_cut_nonneg
#print axioms P3K4.cut_entry
#print axioms P3K4.hankel_minor
#print axioms P3K4.log_convex_one_corner
#print axioms P3K4.C2_t1
#print axioms P3K4.C3_t1
#print axioms P3K4.C4_t1
#print axioms P3K4.s2_01_t1
#print axioms P3K4.s2_02_t1
#print axioms P3K4.s2_03_t1
#print axioms P3K4.s2_12_t1
#print axioms P3K4.s2_13_t1
#print axioms P3K4.s2_23_t1
#print axioms P3K4.I2_t1
#print axioms P3K4.D4_t1
#print axioms P3K4.t1_base
#print axioms P3K4.log_convex_t1t1t1
#print axioms P3K4.row1_fails_t1t1t1
