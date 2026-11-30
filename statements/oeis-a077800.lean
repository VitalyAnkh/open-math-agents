import Mathlib

/-!
# A077800: List of twin primes {p, p+2}

Source: https://oeis.org/A077800
Credit: @VitalyAnkh

A077800 (offset 1) lists, for each twin prime pair (p, p + 2), the two numbers p and p + 2:
3, 5, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, ...

The entry records the rigorous bounds of Platt and Trudgian (2020) for the reciprocal sum:
Sum_{n >= 1} 1/a(n) lies in the interval (1.840503, 2.288490). The conjectured value is
Brun's constant, A065421 = 1.90216058...; only the proved interval is stated here.

Conventions. `TwinPrime p` means that p and p + 2 are both prime. The k-th twin prime pair
(0-indexed) is (p k, p k + 2), and `a` lists these pairs flattened, so a(0) = 3, a(1) = 5,
a(2) = 5, a(3) = 7, ...; this is A077800 read with its offset 1, so the sum below is the
OEIS sum starting from n = 1.
-/

namespace OMA.S_oeis_a077800

/-- `p` is the smaller member of a twin prime pair. -/
def TwinPrime (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- The smaller member of the `k`-th twin prime pair. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth TwinPrime k

/-- A077800: the list of twin primes `p, p + 2`, flattened. -/
noncomputable def a (n : ℕ) : ℕ := if n % 2 = 0 then p (n / 2) else p (n / 2) + 2

/-- The reciprocal sum of A077800 lies in the interval proved by Platt and Trudgian (2020). -/
theorem main : Summable (fun n : ℕ => (1 : ℝ) / (a n : ℝ)) ∧
    (1.840503 : ℝ) < ∑' n : ℕ, (1 : ℝ) / (a n : ℝ) ∧
    ∑' n : ℕ, (1 : ℝ) / (a n : ℝ) < 2.288490 := by
  sorry

end OMA.S_oeis_a077800
