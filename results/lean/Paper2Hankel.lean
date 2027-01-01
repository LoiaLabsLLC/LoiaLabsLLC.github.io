import Mathlib

/-! Paper 2 (Jacobi-Stirling counterexample).  Triangle JS(n,k) = (x k^2 + y k) JS(n-1,k) + JS(n-1,k-1), JS(0,0) = 1;
    row polynomials JS_n(q) = sum_k JS(n,k) q^k.  The 3x3 Hankel determinant of JS_0..JS_4 has a negative
    coefficient (x^2 q^4: -4) and is negative at x = 1/10, y = 0, q = 1.  Every statement re-checked exactly
    on 13 Nov 2026 (s5check.py). -/

namespace Paper2.JacobiStirling

/-- The triangle, by its recurrence. -/
def JS (x y : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (x * ((k : ℚ) + 1) ^ 2 + y * ((k : ℚ) + 1)) * JS x y n (k + 1) + JS x y n k

/-- Row polynomial JS_n(q). -/
def row (x y q : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), JS x y n k * q ^ k

/-- The rows as printed in the note. -/
def J0 (_x _y _q : ℚ) : ℚ := 1
def J1 (_x _y q : ℚ) : ℚ := q
def J2 (x y q : ℚ) : ℚ := q ^ 2 + (x + y) * q
def J3 (x y q : ℚ) : ℚ := q ^ 3 + (5 * x + 3 * y) * q ^ 2 + (x + y) ^ 2 * q
def J4 (x y q : ℚ) : ℚ :=
  q ^ 4 + (14 * x + 6 * y) * q ^ 3 + (21 * x ^ 2 + 24 * x * y + 7 * y ^ 2) * q ^ 2 + (x + y) ^ 3 * q

theorem row_0 (x y q : ℚ) : row x y q 0 = J0 x y q := by
  simp [row, JS, J0]
theorem row_1 (x y q : ℚ) : row x y q 1 = J1 x y q := by
  simp [row, JS, J1, Finset.sum_range_succ]
theorem row_2 (x y q : ℚ) : row x y q 2 = J2 x y q := by
  simp [row, JS, J2, Finset.sum_range_succ] <;> ring
theorem row_3 (x y q : ℚ) : row x y q 3 = J3 x y q := by
  simp [row, JS, J3, Finset.sum_range_succ] <;> ring
theorem row_4 (x y q : ℚ) : row x y q 4 = J4 x y q := by
  simp [row, JS, J4, Finset.sum_range_succ] <;> ring

/-- The 3x3 Hankel determinant, expanded along the first row. -/
def H3 (x y q : ℚ) : ℚ :=
  J0 x y q * (J2 x y q * J4 x y q - J3 x y q * J3 x y q)
  - J1 x y q * (J1 x y q * J4 x y q - J3 x y q * J2 x y q)
  + J2 x y q * (J1 x y q * J3 x y q - J2 x y q * J2 x y q)

/-- H3 is the determinant of the Hankel matrix [JS_(i+j)], i, j = 0, 1, 2. -/
theorem H3_is_det (x y q : ℚ) :
    Matrix.det !![J0 x y q, J1 x y q, J2 x y q; J1 x y q, J2 x y q, J3 x y q; J2 x y q, J3 x y q, J4 x y q]
      = H3 x y q := by
  rw [Matrix.det_fin_three]
  simp [H3] <;> ring

/-- Closed form of the determinant. -/
theorem H3_closed (x y q : ℚ) :
    H3 x y q = 2 * q ^ 3 * (6 * x ^ 3 + 11 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3 - 2 * x ^ 2 * q) := by
  simp only [H3, J0, J1, J2, J3, J4]
  ring

/-- The x^2 q^4 term: H3 = (terms without x^2 q^4) - 4 x^2 q^4. -/
theorem H3_neg_coeff (x y q : ℚ) :
    H3 x y q = 2 * q ^ 3 * (6 * x ^ 3 + 11 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) + (-4) * (x ^ 2 * q ^ 4) := by
  rw [H3_closed]
  ring

/-- At y = 0, q = 1: H3 = 4 x^2 (3x - 1). -/
theorem H3_y0_q1 (x : ℚ) : H3 x 0 1 = 4 * x ^ 2 * (3 * x - 1) := by
  rw [H3_closed]
  ring

/-- The pointwise counterexample: at x = 1/10, y = 0, q = 1 the determinant is -7/250 < 0. -/
theorem H3_at_tenth : H3 (1 / 10) 0 1 = -7 / 250 := by
  rw [H3_y0_q1]
  norm_num

theorem H3_at_tenth_neg : H3 (1 / 10) 0 1 < 0 := by
  rw [H3_at_tenth]
  norm_num

end Paper2.JacobiStirling

#print axioms Paper2.JacobiStirling.row_4
#print axioms Paper2.JacobiStirling.H3_is_det
#print axioms Paper2.JacobiStirling.H3_closed
#print axioms Paper2.JacobiStirling.H3_neg_coeff
#print axioms Paper2.JacobiStirling.H3_at_tenth
#print axioms Paper2.JacobiStirling.H3_at_tenth_neg
