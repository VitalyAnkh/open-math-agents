import Mathlib

/-!
# A224529: Sequence f_n from a paper by Robert Osburn and Brundaban Sahu.

Source: https://oeis.org/A224529
Credit: @VitalyAnkh

OEIS comment (Michael Somos, Sep 21 2013): Conjecture 1.1 of Osburn and Sahu is if p is a
prime and JacobiSymbol(p, 23) = 1 and n > 0 then a(n * p) == a(n) (mod p).

The sequence A224529 is the coefficient sequence f_n of Osburn and Sahu. It is determined by
the recurrence recorded in the OEIS Formula section (Michael Somos, Sep 21 2013):

  n^2 a(n) = (14n^2 - 21n + 9) a(n-1) + (-57n^2 + 171n - 136) a(n-2)
    + (106n^2 - 477n + 551) a(n-3) + (-90n^2 + 540n - 816) a(n-4)
    + (16n^2 - 120n + 224) a(n-5) + (19n^2 - 171n + 380) a(n-6),

with a(k) = 0 for k < 0, and initial values a(0), ..., a(5) = 1, 2, 6, 26, 142, 876, which are
the terms listed in the OEIS entry. The quotient below is exact for every n: the sequence is
integer-valued (the first terms agree with the %S line of the entry).

`jacobiSym (p : ℤ) 23` is Mathlib's Jacobi symbol; for a prime p it coincides with the Legendre
symbol (p / 23), i.e. with JacobiSymbol(p, 23) as used in the source. For p = 23 the symbol is 0,
so the hypothesis `jacobiSym (p : ℤ) 23 = 1` excludes p = 23.
-/

namespace OMA.S_oeis_a224529

/-- A224529: the coefficient sequence f_n of Osburn and Sahu, defined by the polynomial-coefficient
recurrence of the OEIS Formula section. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | 3 => 26
  | 4 => 142
  | 5 => 876
  | n + 6 =>
      let m : ℤ := n + 6
      ((14 * m ^ 2 - 21 * m + 9) * a (n + 5) +
       (-57 * m ^ 2 + 171 * m - 136) * a (n + 4) +
       (106 * m ^ 2 - 477 * m + 551) * a (n + 3) +
       (-90 * m ^ 2 + 540 * m - 816) * a (n + 2) +
       (16 * m ^ 2 - 120 * m + 224) * a (n + 1) +
       (19 * m ^ 2 - 171 * m + 380) * a n) / m ^ 2
  termination_by n => n
  decreasing_by all_goals omega

theorem main : ∀ p n : ℕ, p.Prime → jacobiSym (p : ℤ) 23 = 1 → 0 < n →
    (p : ℤ) ∣ a (n * p) - a n := by
  sorry

end OMA.S_oeis_a224529
