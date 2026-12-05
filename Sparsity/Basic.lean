import Sparsity.Statement

/-! # Basic facts about `P`: convergence, comparison, functional equation, peeling. -/

open Real Finset Filter Topology

namespace Sparsity

lemma three_pow_ge (k : ℕ) : (3 : ℝ) ≤ 3 ^ (k + 1) := by
  calc (3 : ℝ) = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma factor_eq (x : ℝ) (k : ℕ) : factor x k = 1 + -(sin (π * x / 3 ^ (k + 1))) ^ 2 := by
  unfold factor; rw [cos_sq']; ring

/-- Every product `P x` converges. -/
theorem multipliable_factor (x : ℝ) : Multipliable (factor x) := by
  have h : factor x = fun k => 1 + -(sin (π * x / 3 ^ (k + 1))) ^ 2 := funext (factor_eq x)
  rw [h]
  apply multipliable_one_add_of_summable
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 9) (by norm_num)).mul_left
      ((π * x) ^ 2))
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (sin_sq_le_sq).trans ?_
  have h3 : (0:ℝ) < 3 ^ (k + 1) := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h9 : (1 / 9 : ℝ) ^ k * (3 ^ (k + 1)) ^ 2 = 9 := by
    rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul, ← mul_assoc,
      ← mul_pow]
    norm_num
  rw [mul_assoc, h9]; nlinarith [sq_nonneg (π * x)]

lemma factor_nonneg (x : ℝ) (k : ℕ) : 0 ≤ factor x k := sq_nonneg _

lemma P_nonneg (x : ℝ) : 0 ≤ P x :=
  ge_of_tendsto' (multipliable_factor x).hasProd.tendsto_prod_nat
    (fun n => Finset.prod_nonneg (fun k _ => factor_nonneg x k))

/-- Comparison of infinite products with nonnegative factors, factor by factor. -/
lemma tprod_le_of_le {f g : ℕ → ℝ} (hf : Multipliable f) (hg : Multipliable g)
    (h0 : ∀ k, 0 ≤ f k) (h : ∀ k, f k ≤ g k) : ∏' k, f k ≤ ∏' k, g k :=
  le_of_tendsto_of_tendsto' hf.hasProd.tendsto_prod_nat hg.hasProd.tendsto_prod_nat
    (fun n => Finset.prod_le_prod₀ (fun k _ => h0 k) (fun k _ => h k))

/-- Functional equation `P(3x) = cos²(πx) P(x)`. -/
theorem P_three_mul (x : ℝ) : P (3 * x) = cos (π * x) ^ 2 * P x := by
  have h0 : factor (3 * x) 0 = cos (π * x) ^ 2 := by
    unfold factor; rw [show π * (3 * x) / 3 ^ (0 + 1) = π * x by ring]
  have h1 : ∀ k, factor (3 * x) (k + 1) = factor x k := by
    intro k; unfold factor
    rw [show π * (3 * x) / 3 ^ (k + 1 + 1) = π * x / 3 ^ (k + 1) by rw [pow_succ]; field_simp]
  have hm : Multipliable (fun k => factor (3 * x) (k + 1)) := by
    rw [funext h1]; exact multipliable_factor x
  unfold P
  rw [tprod_eq_zero_mul' hm, h0, tprod_congr h1]

lemma P_neg (x : ℝ) : P (-x) = P x := by
  unfold P; apply tprod_congr; intro k; unfold factor
  rw [show π * -x / 3 ^ (k + 1) = -(π * x / 3 ^ (k + 1)) by ring, cos_neg]

lemma P_abs (x : ℝ) : P |x| = P x := by
  rcases abs_choice x with h | h <;> rw [h]; exact P_neg x

lemma cos_sq_add_int_mul_pi (θ : ℝ) (q : ℤ) : cos (θ + q * π) ^ 2 = cos θ ^ 2 := by
  rw [cos_sq, cos_sq θ, show 2 * (θ + q * π) = 2 * θ + q * (2 * π) by ring,
    cos_add_int_mul_two_pi]

lemma cos_sq_pi_sub (θ : ℝ) : cos (π - θ) ^ 2 = cos θ ^ 2 := by
  rw [cos_pi_sub, neg_sq]

/-- Peeling identity: `P(y + d + 3q) = cos²(π (y+d)/3) · P((y+d)/3 + q)`. -/
theorem peel (y : ℝ) (d q : ℤ) :
    P (y + ((d + 3 * q : ℤ) : ℝ)) = cos (π * ((y + d) / 3)) ^ 2 * P ((y + d) / 3 + q) := by
  rw [show y + ((d + 3 * q : ℤ) : ℝ) = 3 * ((y + d) / 3 + q) by push_cast; ring, P_three_mul,
    mul_add, show π * (q : ℝ) = q * π by ring, cos_sq_add_int_mul_pi]

/-! ## Balanced ternary digit count -/

lemma sNZ_zero : sNZ 0 = 0 := by rw [sNZ]; simp

lemma sNZ_three_mul (q : ℤ) : sNZ (3 * q) = sNZ q := by
  by_cases hq : q = 0
  · subst hq; simp
  rw [sNZ, if_neg (by omega), if_pos (by omega)]; congr 1; omega

lemma sNZ_three_mul_add_one (q : ℤ) : sNZ (1 + 3 * q) = 1 + sNZ q := by
  rw [sNZ, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

lemma sNZ_three_mul_sub_one (q : ℤ) : sNZ (-1 + 3 * q) = 1 + sNZ q := by
  rw [sNZ, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega

lemma int_cases (m : ℤ) : ∃ q : ℤ, (m = 3 * q ∨ m = 1 + 3 * q ∨ m = -1 + 3 * q) ∧
    (m ≠ 0 → q.natAbs < m.natAbs) :=
  ⟨(m + 1) / 3, by omega, by omega⟩

end Sparsity
