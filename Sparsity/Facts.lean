import Sparsity.Basic

/-! # Inequalities for `P`, all proved factor by factor. -/

open Real Finset Filter Topology

namespace Sparsity

lemma factor_eq_c (x : ℝ) (k : ℕ) : factor x k = cos (x * (π / 3 ^ (k + 1))) ^ 2 := by
  unfold factor; rw [show π * x / 3 ^ (k + 1) = x * (π / 3 ^ (k + 1)) by ring]

lemma c_pos (k : ℕ) : 0 < π / 3 ^ (k + 1) := by positivity

lemma c_le (k : ℕ) : π / 3 ^ (k + 1) ≤ π / 3 :=
  div_le_div_of_nonneg_left pi_pos.le (by norm_num) (three_pow_ge k)

/-- (F1) `P` is antitone on `[0, 3/2]`. -/
theorem P_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 2) : P b ≤ P a := by
  unfold P
  refine tprod_le_of_le (multipliable_factor b) (multipliable_factor a) (factor_nonneg b)
    (fun k => ?_)
  rw [factor_eq_c, factor_eq_c]
  have hc := c_pos k
  have hc' := c_le k
  have h1 : 0 ≤ a * (π / 3 ^ (k + 1)) := by positivity
  have h2 : a * (π / 3 ^ (k + 1)) ≤ b * (π / 3 ^ (k + 1)) := by nlinarith
  have h3 : b * (π / 3 ^ (k + 1)) ≤ π / 2 := by nlinarith [pi_pos]
  have hcb : 0 ≤ cos (b * (π / 3 ^ (k + 1))) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h3⟩
  exact pow_le_pow_left₀ hcb (cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [pi_pos]) h2) 2

/-- (F2, cross-multiplied) for `0 ≤ s ≤ t ≤ 1/2`: `P(t) P(1-s) ≤ P(s) P(1-t)`. -/
theorem P_cross {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    P t * P (1 - s) ≤ P s * P (1 - t) := by
  unfold P
  rw [← (multipliable_factor t).tprod_mul (multipliable_factor (1 - s)),
    ← (multipliable_factor s).tprod_mul (multipliable_factor (1 - t))]
  refine tprod_le_of_le ((multipliable_factor t).mul (multipliable_factor (1 - s)))
    ((multipliable_factor s).mul (multipliable_factor (1 - t)))
    (fun k => mul_nonneg (factor_nonneg _ _) (factor_nonneg _ _)) (fun k => ?_)
  simp only [factor_eq_c]
  set c := π / 3 ^ (k + 1) with hcdef
  have hc := c_pos k
  have hc' := c_le k
  rw [← mul_pow, ← mul_pow]
  have nn : ∀ z, 0 ≤ z → z ≤ 1 → 0 ≤ cos (z * c) := fun z h0 h1 =>
    cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have k1 : cos (t * c) * cos ((1 - s) * c) = (cos ((1 + t - s) * c) + cos ((s + t - 1) * c)) / 2 := by
    rw [show (1 + t - s) * c = t * c + (1 - s) * c by ring,
      show (s + t - 1) * c = t * c - (1 - s) * c by ring, cos_add, cos_sub]; ring
  have k2 : cos (s * c) * cos ((1 - t) * c) = (cos ((1 + s - t) * c) + cos ((s + t - 1) * c)) / 2 := by
    rw [show (1 + s - t) * c = s * c + (1 - t) * c by ring,
      show (s + t - 1) * c = s * c - (1 - t) * c by ring, cos_add, cos_sub]; ring
  have hcos : cos ((1 + t - s) * c) ≤ cos ((1 + s - t) * c) :=
    cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [pi_pos]) (by nlinarith)
  refine pow_le_pow_left₀ (mul_nonneg (nn t (by linarith) (by linarith))
    (nn (1 - s) (by linarith) (by linarith))) ?_ 2
  rw [k1, k2]; linarith

/-- Partial products of `P(1/4)` stay above `1/2 + (1/2)·3^{-n}`. -/
lemma partial_quarter (n : ℕ) :
    1 / 2 + 1 / 2 * (1 / 3 : ℝ) ^ n ≤ ∏ k ∈ range n, factor (1 / 4) k := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ]
    set c : ℝ := (1 / 3) ^ n with hc
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hf : 1 - c / 3 ≤ factor (1 / 4) n := by
      rw [factor_eq]
      set θ := π * (1 / 4) / 3 ^ (n + 1)
      have hθ0 : 0 ≤ θ := by positivity
      have h3 : (3:ℝ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
      have hc3 : c * 3 ^ n = 1 := by rw [hc, ← mul_pow]; norm_num
      have hθ : θ ≤ c / 3 := by
        have h3p : (0:ℝ) < 3 ^ n := by positivity
        simp only [θ]
        rw [div_le_iff₀ (by positivity), h3]
        nlinarith [pi_lt_four]
      have hθ1 : θ ≤ 1 := by linarith
      nlinarith [sin_sq_le_sq (x := θ)]
    have hp : 0 ≤ ∏ k ∈ range n, factor (1 / 4) k := prod_nonneg (fun k _ => factor_nonneg _ _)
    rw [pow_succ]
    nlinarith

lemma P_quarter_ge : 1 / 2 ≤ P (1 / 4) :=
  ge_of_tendsto' (multipliable_factor (1 / 4)).hasProd.tendsto_prod_nat
    (fun n => le_trans (by have : (0:ℝ) ≤ 1 / 2 * (1 / 3) ^ n := by positivity
                           linarith) (partial_quarter n))

lemma P_quarter_pos : 0 < P (1 / 4) := lt_of_lt_of_le (by norm_num) P_quarter_ge

lemma P_three_quarters : P (3 / 4) = P (1 / 4) / 2 := by
  rw [show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num, P_three_mul,
    show π * (1 / 4) = π / 4 by ring, cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]
  ring

/-- Fact A: `2 P(1-t) ≤ P(t)` for `0 ≤ t ≤ 1/4`. -/
theorem factA {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) : 2 * P (1 - t) ≤ P t := by
  have h := P_cross h0 h1 (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, P_three_quarters] at h
  have hp := P_quarter_pos
  nlinarith

/-- Fact A': `P(t) ≤ 2 P(1-t)` for `1/4 ≤ t ≤ 1/2`. -/
theorem factA' {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t ≤ 1 / 2) : P t ≤ 2 * P (1 - t) := by
  have h := P_cross (by norm_num) h0 h1
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, P_three_quarters] at h
  have hp := P_quarter_pos
  nlinarith

end Sparsity
