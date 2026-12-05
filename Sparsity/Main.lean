import Sparsity.Facts

/-! # The potential `V`, the one-step inequality, the Key Lemma and the theorem. -/

open Real Finset Filter Topology

namespace Sparsity

/-- The potential `V(y) = max(P(y), 2 P(1 - |y|))`. -/
noncomputable def V (y : ℝ) : ℝ := max (P y) (2 * P (1 - |y|))

lemma P_le_V (y : ℝ) : P y ≤ V y := le_max_left _ _

lemma P_one_sub_le_V (y : ℝ) : 2 * P (1 - |y|) ≤ V y := le_max_right _ _

lemma V_neg (y : ℝ) : V (-y) = V y := by unfold V; rw [P_neg, abs_neg]

lemma cos_sq_nonneg (θ : ℝ) : 0 ≤ cos θ ^ 2 := sq_nonneg _

/-! ## One-step inequality for `0 ≤ y ≤ 1/2` -/

lemma step0_nn {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    cos (π * (y / 3)) ^ 2 * V (y / 3) ≤ V y := by
  have hP : cos (π * (y / 3)) ^ 2 * P (y / 3) = P y := by
    rw [← P_three_mul]; congr 1; ring
  have hVy : V (y / 3) = max (P (y / 3)) (2 * P (1 - y / 3)) := by
    unfold V; rw [abs_of_nonneg (by linarith : 0 ≤ y / 3)]
  rw [hVy, mul_max_of_nonneg _ _ (cos_sq_nonneg _)]
  refine max_le (by rw [hP]; exact P_le_V y) ?_
  have hA := factA (t := y / 3) (by linarith) (by linarith)
  calc cos (π * (y / 3)) ^ 2 * (2 * P (1 - y / 3))
      ≤ cos (π * (y / 3)) ^ 2 * P (y / 3) := mul_le_mul_of_nonneg_left hA (cos_sq_nonneg _)
    _ = P y := hP
    _ ≤ _ := P_le_V y

lemma stepP_nn {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    cos (π * ((y + 1) / 3)) ^ 2 * V ((y + 1) / 3) ≤ 1 / 2 * V y := by
  have hP : cos (π * ((y + 1) / 3)) ^ 2 * P ((y + 1) / 3) = P (y + 1) := by
    rw [← P_three_mul]; congr 1; ring
  have hV1 := P_one_sub_le_V y
  have hV2 := P_le_V y
  rw [abs_of_nonneg h0] at hV1
  have hVy : V ((y + 1) / 3) = max (P ((y + 1) / 3)) (2 * P (1 - (y + 1) / 3)) := by
    unfold V; rw [abs_of_nonneg (by linarith : 0 ≤ (y + 1) / 3)]
  rw [hVy, mul_max_of_nonneg _ _ (cos_sq_nonneg _)]
  refine max_le ?_ ?_
  · rw [hP]
    have := P_anti (a := 1 - y) (b := y + 1) (by linarith) (by linarith) (by linarith)
    linarith
  · -- the cosine factor is at most 1/4
    have hcos0 : 0 ≤ cos (π * ((y + 1) / 3)) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hcos1 : cos (π * ((y + 1) / 3)) ≤ 1 / 2 := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    have hc : cos (π * ((y + 1) / 3)) ^ 2 ≤ 1 / 4 := by nlinarith
    have hA := P_anti (a := y) (b := 1 - (y + 1) / 3) h0 (by linarith) (by linarith)
    have hp := P_nonneg (1 - (y + 1) / 3)
    calc cos (π * ((y + 1) / 3)) ^ 2 * (2 * P (1 - (y + 1) / 3))
        ≤ 1 / 4 * (2 * P (1 - (y + 1) / 3)) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ ≤ 1 / 2 * P y := by linarith
      _ ≤ 1 / 2 * V y := by linarith

lemma stepM_nn {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    cos (π * ((y - 1) / 3)) ^ 2 * V ((y - 1) / 3) ≤ 1 / 2 * V y := by
  have hP : cos (π * ((y - 1) / 3)) ^ 2 * P ((y - 1) / 3) = P (1 - y) := by
    rw [← P_three_mul, ← P_neg]; congr 1; ring
  have hV1 := P_one_sub_le_V y
  rw [abs_of_nonneg h0] at hV1
  have hbranchP : cos (π * ((y - 1) / 3)) ^ 2 * P ((y - 1) / 3) ≤ 1 / 2 * V y := by
    rw [hP]; linarith
  have hVy : V ((y - 1) / 3) = max (P ((y - 1) / 3)) (2 * P (1 - -((y - 1) / 3))) := by
    unfold V; rw [abs_of_nonpos (by linarith : (y - 1) / 3 ≤ 0)]
  rw [hVy, mul_max_of_nonneg _ _ (cos_sq_nonneg _)]
  refine max_le hbranchP ?_
  rcases le_total (1 / 4) y with hy | hy
  · -- `|y'| ≤ 1/4`: branch 2 is dominated by branch P (Fact A)
    have hA := factA (t := -((y - 1) / 3)) (by linarith) (by linarith)
    rw [P_neg] at hA
    exact le_trans (mul_le_mul_of_nonneg_left hA (cos_sq_nonneg _)) hbranchP
  · -- `0 ≤ y ≤ 1/4`
    have e1 : 1 - -((y - 1) / 3) = 3 * ((2 + y) / 9) := by ring
    rw [e1, P_three_mul]
    have hcA : cos (π * ((y - 1) / 3)) = cos (π * (1 - y) / 3) := by
      rw [← cos_neg]; congr 1; ring
    rw [hcA]
    have k1 : cos (π * (1 - y) / 3) * cos (π * ((2 + y) / 9)) =
        (cos (π * (5 - 2 * y) / 9) + cos (π * (1 - 4 * y) / 9)) / 2 := by
      rw [show π * (5 - 2 * y) / 9 = π * (1 - y) / 3 + π * ((2 + y) / 9) by ring,
        show π * (1 - 4 * y) / 9 = π * (1 - y) / 3 - π * ((2 + y) / 9) by ring, cos_add, cos_sub]
      ring
    have hAB1 : cos (π * (5 - 2 * y) / 9) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    have hAB2 : -1 ≤ cos (π * (5 - 2 * y) / 9) := neg_one_le_cos _
    have hAB3 : 0 ≤ cos (π * (1 - 4 * y) / 9) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hAB4 : cos (π * (1 - 4 * y) / 9) ≤ 1 := cos_le_one _
    have hprod : cos (π * (1 - y) / 3) ^ 2 * cos (π * ((2 + y) / 9)) ^ 2 ≤ 1 / 4 := by
      rw [← mul_pow, k1]; nlinarith
    have hmono := P_anti (a := y) (b := (2 + y) / 9) h0 (by linarith) (by linarith)
    have hp := P_nonneg ((2 + y) / 9)
    have hV2 := P_le_V y
    calc cos (π * (1 - y) / 3) ^ 2 * (2 * (cos (π * ((2 + y) / 9)) ^ 2 * P ((2 + y) / 9)))
        = 2 * (cos (π * (1 - y) / 3) ^ 2 * cos (π * ((2 + y) / 9)) ^ 2) * P ((2 + y) / 9) := by
          ring
      _ ≤ 2 * (1 / 4) * P ((2 + y) / 9) := by
          apply mul_le_mul_of_nonneg_right _ hp; linarith
      _ ≤ 1 / 2 * V y := by linarith

/-! ## One-step inequality for all `|y| ≤ 1/2` (by symmetry) -/

lemma step0 {y : ℝ} (hy : |y| ≤ 1 / 2) : cos (π * (y / 3)) ^ 2 * V (y / 3) ≤ V y := by
  rcases le_total 0 y with h | h
  · exact step0_nn h (by linarith [le_abs_self y])
  · have := step0_nn (y := -y) (by linarith) (by linarith [neg_abs_le y])
    rwa [V_neg, show π * (-y / 3) = -(π * (y / 3)) by ring, cos_neg,
      show -y / 3 = -(y / 3) by ring, V_neg] at this

lemma stepP {y : ℝ} (hy : |y| ≤ 1 / 2) :
    cos (π * ((y + 1) / 3)) ^ 2 * V ((y + 1) / 3) ≤ 1 / 2 * V y := by
  rcases le_total 0 y with h | h
  · exact stepP_nn h (by linarith [le_abs_self y])
  · have := stepM_nn (y := -y) (by linarith) (by linarith [neg_abs_le y])
    rwa [V_neg, show π * ((-y - 1) / 3) = -(π * ((y + 1) / 3)) by ring, cos_neg,
      show (-y - 1) / 3 = -((y + 1) / 3) by ring, V_neg] at this

lemma stepM {y : ℝ} (hy : |y| ≤ 1 / 2) :
    cos (π * ((y - 1) / 3)) ^ 2 * V ((y - 1) / 3) ≤ 1 / 2 * V y := by
  rcases le_total 0 y with h | h
  · exact stepM_nn h (by linarith [le_abs_self y])
  · have := stepP_nn (y := -y) (by linarith) (by linarith [neg_abs_le y])
    rwa [V_neg, show π * ((-y + 1) / 3) = -(π * ((y - 1) / 3)) by ring, cos_neg,
      show (-y + 1) / 3 = -((y - 1) / 3) by ring, V_neg] at this

/-! ## Key Lemma -/

/-- Key Lemma: `P(y + m) ≤ 2^{-s(m)} V(y)` for `|y| ≤ 1/2` and every integer `m`. -/
theorem key (N : ℕ) : ∀ m : ℤ, m.natAbs ≤ N → ∀ y : ℝ, |y| ≤ 1 / 2 →
    P (y + m) ≤ (1 / 2) ^ sNZ m * V y := by
  induction N with
  | zero =>
    intro m hm y _
    have : m = 0 := by omega
    subst this; simp [sNZ_zero, P_le_V]
  | succ N ih =>
    intro m hm y hy
    by_cases hm0 : m = 0
    · subst hm0; simp [sNZ_zero, P_le_V]
    obtain ⟨q, hq, hlt⟩ := int_cases m
    have hqN : q.natAbs ≤ N := by have := hlt hm0; omega
    have hy' := abs_le.mp hy
    rcases hq with rfl | rfl | rfl
    · have e := peel y 0 q
      simp only [Int.cast_zero, add_zero, zero_add] at e
      rw [e, sNZ_three_mul]
      have hI := ih q hqN (y / 3) (by rw [abs_le]; constructor <;> linarith)
      have hs := step0 hy
      have hc := cos_sq_nonneg (π * (y / 3))
      calc cos (π * (y / 3)) ^ 2 * P (y / 3 + q)
          ≤ cos (π * (y / 3)) ^ 2 * ((1 / 2) ^ sNZ q * V (y / 3)) :=
            mul_le_mul_of_nonneg_left hI hc
        _ = (1 / 2) ^ sNZ q * (cos (π * (y / 3)) ^ 2 * V (y / 3)) := by ring
        _ ≤ (1 / 2) ^ sNZ q * V y := mul_le_mul_of_nonneg_left hs (by positivity)
    · have e := peel y 1 q
      simp only [Int.cast_one] at e
      rw [e, sNZ_three_mul_add_one]
      have hI := ih q hqN ((y + 1) / 3) (by rw [abs_le]; constructor <;> linarith)
      have hs := stepP hy
      have hc := cos_sq_nonneg (π * ((y + 1) / 3))
      calc cos (π * ((y + 1) / 3)) ^ 2 * P ((y + 1) / 3 + q)
          ≤ cos (π * ((y + 1) / 3)) ^ 2 * ((1 / 2) ^ sNZ q * V ((y + 1) / 3)) :=
            mul_le_mul_of_nonneg_left hI hc
        _ = (1 / 2) ^ sNZ q * (cos (π * ((y + 1) / 3)) ^ 2 * V ((y + 1) / 3)) := by ring
        _ ≤ (1 / 2) ^ sNZ q * (1 / 2 * V y) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (1 / 2) ^ (1 + sNZ q) * V y := by ring
    · have e := peel y (-1) q
      simp only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at e
      rw [e, sNZ_three_mul_sub_one]
      have hI := ih q hqN ((y - 1) / 3) (by rw [abs_le]; constructor <;> linarith)
      have hs := stepM hy
      have hc := cos_sq_nonneg (π * ((y - 1) / 3))
      calc cos (π * ((y - 1) / 3)) ^ 2 * P ((y - 1) / 3 + q)
          ≤ cos (π * ((y - 1) / 3)) ^ 2 * ((1 / 2) ^ sNZ q * V ((y - 1) / 3)) :=
            mul_le_mul_of_nonneg_left hI hc
        _ = (1 / 2) ^ sNZ q * (cos (π * ((y - 1) / 3)) ^ 2 * V ((y - 1) / 3)) := by ring
        _ ≤ (1 / 2) ^ sNZ q * (1 / 2 * V y) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (1 / 2) ^ (1 + sNZ q) * V y := by ring

/-! ## The theorem -/

lemma V_third : V (1 / 3) ≤ 2 * P (2 / 3) := by
  unfold V
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 3), show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num]
  refine max_le ?_ le_rfl
  have := factA' (t := 1 / 3) (by norm_num) (by norm_num)
  rwa [show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num] at this

lemma cos_sq_pi_third : cos (π * (1 / 3)) ^ 2 = 1 / 4 := by
  rw [show π * (1 / 3) = π / 3 by ring, cos_pi_div_three]; norm_num

theorem main (N : ℕ) : ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ N → W n ≤ Cstar * (1 / 2) ^ sNZ n := by
  induction N with
  | zero => intro n hn hN; omega
  | succ N ih =>
    intro n hn hN
    obtain ⟨q, hq, hlt⟩ := int_cases n
    have hqN : q.natAbs ≤ N := by have := hlt hn; omega
    have hC : 0 ≤ (1 / 2 : ℝ) ^ sNZ q := by positivity
    unfold W Cstar
    rcases hq with rfl | rfl | rfl
    · have hq0 : q ≠ 0 := by omega
      have := ih q hq0 hqN
      unfold W Cstar at this
      rw [sNZ_three_mul, show ((3 * q : ℤ) : ℝ) = 3 * (q : ℝ) by push_cast; ring, P_three_mul,
        show π * (q : ℝ) = 0 + q * π by ring, cos_sq_add_int_mul_pi, cos_zero]
      linarith
    · have e := peel 0 1 q
      simp only [Int.cast_one, zero_add] at e
      rw [e, cos_sq_pi_third, sNZ_three_mul_add_one]
      have hK := key q.natAbs q le_rfl (1 / 3) (by rw [abs_le]; constructor <;> norm_num)
      have hV := V_third
      calc 1 / 4 * P (1 / 3 + q) ≤ 1 / 4 * ((1 / 2) ^ sNZ q * V (1 / 3)) := by linarith
        _ ≤ 1 / 4 * ((1 / 2) ^ sNZ q * (2 * P (2 / 3))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hV hC
        _ = P (2 / 3) * (1 / 2) ^ (1 + sNZ q) := by ring
    · have e := peel 0 (-1) q
      simp only [Int.cast_neg, Int.cast_one, zero_add] at e
      rw [e, show π * (-1 / 3) = -(π * (1 / 3)) by ring, cos_neg, cos_sq_pi_third,
        sNZ_three_mul_sub_one]
      have hK := key q.natAbs q le_rfl (-1 / 3) (by rw [abs_le]; constructor <;> norm_num)
      have hV := V_third
      rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, V_neg] at hK
      rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num] 
      calc 1 / 4 * P (-(1 / 3) + q) ≤ 1 / 4 * ((1 / 2) ^ sNZ q * V (1 / 3)) := by linarith
        _ ≤ 1 / 4 * ((1 / 2) ^ sNZ q * (2 * P (2 / 3))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hV hC
        _ = P (2 / 3) * (1 / 2) ^ (1 + sNZ q) := by ring

/-- **Sparsity theorem.** -/
theorem sparsity : Claim :=
  ⟨multipliable_factor, fun n hn => main n.natAbs n hn le_rfl⟩

/-- Sanity: `C* = 4 W(2)`, so the bound is attained at `n = 2` (`sNZ 2 = 2`). -/
theorem Cstar_eq : Cstar = 4 * W 2 := by
  unfold Cstar W
  rw [show ((2 : ℤ) : ℝ) = 3 * (2 / 3) by norm_num, P_three_mul,
    show π * (2 / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

theorem sharp_at_two : W 2 = Cstar * (1 / 2) ^ sNZ 2 := by
  rw [Cstar_eq, show sNZ 2 = 2 by norm_num [sNZ]]; ring

end Sparsity
