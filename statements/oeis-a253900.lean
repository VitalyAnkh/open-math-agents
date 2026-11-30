import Mathlib

/-!
# A253900: a(n) is the number of squares of the form x^2 + x + n^2 for 0 <= x <= n^2.

Source: https://oeis.org/A253900
Credit: @VitalyAnkh

The OEIS entry states (Conjecture): the probability that a(n) is a power of 2 is such that
0.703 < p(a(n) = 2^p) < 0.705.

Here `a n` is literally the number of integers `x` with `0 ≤ x ≤ n^2` for which
`x^2 + x + n^2` is a perfect square (a square of a natural number), as in the OEIS name.
A natural number `m` is a power of two exactly when `m = 2 ^ Nat.log2 m` (this holds for
`m = 1 = 2^0` as well, and fails for `m = 0`), so `IsPow2` below is the usual notion
including `1`.

The conjecture is stated as: the natural density (probability) of the set of `n` for which
`a n` is a power of 2 exists and lies strictly between 0.703 and 0.705.
-/

namespace OMA.S_oeis_a253900

/-- The number of `x` with `0 ≤ x ≤ n^2` such that `x^2 + x + n^2` is a perfect square. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n ^ 2 + 1)).filter
    (fun x => Nat.sqrt (x ^ 2 + x + n ^ 2) ^ 2 = x ^ 2 + x + n ^ 2)).card

/-- `m` is a power of two (including `1 = 2^0`). -/
abbrev IsPow2 (m : ℕ) : Prop := m = 2 ^ Nat.log2 m

/-- The number of `n < N` for which `a n` is a power of two. -/
def count (N : ℕ) : ℕ := ((Finset.range N).filter (fun n => IsPow2 (a n))).card

theorem main : ∃ p : ℝ,
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / (N : ℝ)) Filter.atTop (nhds p) ∧
    (703 : ℝ) / 1000 < p ∧ p < (705 : ℝ) / 1000 := by
  sorry

end OMA.S_oeis_a253900
