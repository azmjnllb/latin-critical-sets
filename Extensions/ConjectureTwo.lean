import Main
namespace Third

/-- The lower cut of 3^(log₂ n), evaluated against an integer deficit d.
For each rational a/b ≤ log₂ n, require 3^(a/b) ≤ d.
The two comparisons are expressed by clearing the positive denominator. -/
def C2Bound (n d : Nat) := ∀ a b : Nat, 0 < b → 2^a ≤ n^b → 3^a ≤ d^b

theorem violatesTwo : ∃ p : List T, Critical 9216 p ∧
    84051968 ≤ p.length ∧ ¬ C2Bound 9216 (9216^2 - p.length) := by
  obtain ⟨p,h,hp⟩ := lower
  refine ⟨p,h,hp,fun le => ?_⟩
  have hh := le 13 1 (by decide) (by decide)
  rw [Nat.pow_one] at hh
  omega

theorem conjectureTwoFalse :
    ¬ ∀ n (p : List T), 0 < n → Critical n p → C2Bound n (n^2-p.length) := by
  obtain ⟨p,h,_,bad⟩ := violatesTwo
  exact fun claim => bad (claim 9216 p (by decide) h)
#print axioms conjectureTwoFalse
end Third
