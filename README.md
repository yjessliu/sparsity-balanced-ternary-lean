# Cantor-measure Fourier coefficients and balanced-ternary digits: a Lean proof

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24876073.svg)](https://doi.org/10.5281/zenodo.24876073)

This repository contains a complete Lean 4 + Mathlib proof of the following theorem.

**Theorem.** For an integer n ≠ 0 let

    W(n) = ∏_{k≥1} cos²(π n / 3^k),

which is the squared Fourier coefficient at n of the Cantor-type measure on [0,1] carried by numbers whose ternary digits
are 0 or 1. Let s(n) be the number of nonzero digits of n in balanced ternary (digits −1, 0, 1). Then

    W(n) ≤ C* · 2^{−s(n)},   where C* = ∏_{k≥1} cos²(2π / 3^{k+1}) ≈ 0.5518628.

The constant is sharp: equality holds at n = 2 (and n = ±2·3^k). The base 1/2 cannot be replaced by anything smaller.
The proof uses no numerical approximations: its only numerical inputs are cos(π/3) = 1/2, cos²(π/4) = 1/2 and π < 4.

**What Lean proves and what it does not.** Lean proves the bound W(n) ≤ C*·2^{−s(n)} for every n ≠ 0, and equality at
n = 2 only (`Cstar_eq`, `sharp_at_two`). Three statements above are proved in the accompanying paper but are *not*
formalized: equality at n = ±2·3^k, the fact that the base 1/2 cannot be made smaller, and the numerical value
C* ≈ 0.5518628.

## The statement

Everything the theorem depends on is in [`Sparsity/Statement.lean`](Sparsity/Statement.lean):

```lean
def sNZ (n : ℤ) : ℕ :=                       -- nonzero balanced-ternary digits
  if n = 0 then 0
  else if n % 3 = 0 then sNZ (n / 3)
  else if n % 3 = 1 then 1 + sNZ ((n - 1) / 3)
  else 1 + sNZ ((n + 1) / 3)

def factor (x : ℝ) (k : ℕ) : ℝ := cos (π * x / 3 ^ (k + 1)) ^ 2
def P (x : ℝ) : ℝ := ∏' k : ℕ, factor x k
def W (n : ℤ) : ℝ := P n
def Cstar : ℝ := P (2 / 3)

def Claim : Prop :=
  (∀ x : ℝ, Multipliable (factor x)) ∧
  ∀ n : ℤ, n ≠ 0 → W n ≤ Cstar * (1 / 2) ^ sNZ n
```

The first half of `Claim` says every infinite product converges, so the bound is about genuine limits.
The proof is `theorem Sparsity.sparsity : Claim` in [`Sparsity/Main.lean`](Sparsity/Main.lean); sharpness is
`Sparsity.Cstar_eq : Cstar = 4 * W 2` and `Sparsity.sharp_at_two`.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints that `Sparsity.sparsity` depends only on `[propext, Classical.choice, Quot.sound]`, Lean's three
standard axioms: no `sorry`, no `native_decide`, no added axioms.

## Idea of the proof

The balanced digits of n are exactly the nearest-integer positions of n/3^i, so each nonzero digit forces one cosine factor
to be at most cos²(π/6) = 3/4 (the classical Erdős–Kahane argument gives (3/4)^{s(n)}). A one-variable potential function,
V(y) = max(P(y), 2P(1−|y|)), carries the savings of cheap steps forward and improves 3/4 to exactly 1/2.

## Use of generative AI

The theorem and its proof were found by AI agents (Anthropic Claude models, run in Claude Code) directed by the author, on
3 December 2026, and checked by an independent AI referee pass. This Lean formalization was written by an AI agent on
5 December 2026; literature searches were AI-run. The author directed the research and is responsible for the content;
trust in the theorem rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
