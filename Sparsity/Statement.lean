import Mathlib

/-!
# Sparsity bound for the ternary Riesz weight — statement only

* `sNZ n` is the number of nonzero digits of the integer `n` written in *balanced ternary*
  (digits `-1, 0, 1`). It is computed by peeling off the last digit: if `n ≡ 0 (mod 3)` the
  last digit is `0`; if `n ≡ 1` it is `+1`; if `n ≡ 2 (mod 3)` it is `-1`
  (and then `n = d + 3 n'`).
  Examples: `2 = 3 - 1` (two nonzero digits), `5 = 9 - 3 - 1` (three), `13 = 9 + 3 + 1` (three),
  `-2 = -3 + 1` (two).
* `P x = ∏_{k ≥ 1} cos²(π x / 3^k)`, as a Mathlib infinite product `∏'`.
  (The factor with index `k : ℕ` is `cos²(π x / 3^(k+1))`.)
* `W n = P n` and `Cstar = P (2/3)` (`≈ 0.5518628`).

The claim says: every such product converges (so `∏'` is a genuine limit, not Mathlib's junk
value `1`), and `W n ≤ Cstar · 2^{-sNZ n}` for all integers `n ≠ 0`.
-/

open Real

/-- Number of nonzero digits of `n` in balanced ternary. -/
def sNZ (n : ℤ) : ℕ :=
  if n = 0 then 0
  else if n % 3 = 0 then sNZ (n / 3)
  else if n % 3 = 1 then 1 + sNZ ((n - 1) / 3)
  else 1 + sNZ ((n + 1) / 3)
termination_by n.natAbs
decreasing_by all_goals omega

-- sanity checks, verified by Lean:
example : sNZ 0 = 0 := by norm_num [sNZ]
example : sNZ 1 = 1 := by norm_num [sNZ]
example : sNZ 2 = 2 := by norm_num [sNZ]      -- 2 = 3 - 1
example : sNZ 4 = 2 := by norm_num [sNZ]      -- 4 = 3 + 1
example : sNZ 5 = 3 := by norm_num [sNZ]      -- 5 = 9 - 3 - 1
example : sNZ 13 = 3 := by norm_num [sNZ]     -- 13 = 9 + 3 + 1
example : sNZ (-2) = 2 := by norm_num [sNZ]   -- -2 = -3 + 1
example : sNZ 18 = 2 := by norm_num [sNZ]     -- 18 = 27 - 9
example : sNZ 26 = 2 := by norm_num [sNZ]     -- 26 = 27 - 1

/-- The `k`-th factor (`k = 0, 1, 2, …`) of `P x`: `cos²(π x / 3^(k+1))`. -/
noncomputable def factor (x : ℝ) (k : ℕ) : ℝ := cos (π * x / 3 ^ (k + 1)) ^ 2

/-- `P x = ∏_{k ≥ 1} cos²(π x / 3^k)`. -/
noncomputable def P (x : ℝ) : ℝ := ∏' k : ℕ, factor x k

/-- The Riesz weight `W n = ∏_{k ≥ 1} cos²(π n / 3^k)`. -/
noncomputable def W (n : ℤ) : ℝ := P n

/-- The constant `C* = P(2/3)`. -/
noncomputable def Cstar : ℝ := P (2 / 3)

/-- The main claim. -/
def Claim : Prop :=
  (∀ x : ℝ, Multipliable (factor x)) ∧
  ∀ n : ℤ, n ≠ 0 → W n ≤ Cstar * (1 / 2) ^ sNZ n
