import Result
import Standard
set_option autoImplicit false
namespace Third

/-- A counterexample with no list-based notion of completion in the conclusion. -/
theorem beanMahmoodian :
    ∃ p : List T, p.Nodup ∧ 84051968 ≤ p.length ∧
    9216^2 < p.length + 96^3 ∧
    ∃ S : T → Prop, Square 9216 S ∧ (∀ t ∈ p, S t) ∧
    (∀ R, Square 9216 R → (∀ t ∈ p, R t) → S = R) ∧
    (∀ t ∈ p, ∃ R, Square 9216 R ∧ (∀ u ∈ p, u ≠ t → R u) ∧ ¬R t) := by
  obtain ⟨p,h,hsize⟩ := lower
  obtain ⟨nd,S,hs,he,hu,hm⟩ := ordinary h
  refine ⟨p,nd,hsize,by omega,S,hs,he,hu,?_⟩
  intro t ht
  obtain ⟨R,hr,hp,no⟩ := hm t ht
  exact ⟨R,hr,fun u h ne => hp u ((List.mem_erase_of_ne ne).mpr h),no⟩

theorem squareOrder : 96^2 = (9216 : Nat) ∧ 9216^2 - 96^3 = (84049920 : Nat) := by decide

#print Square
#print beanMahmoodian
#print axioms beanMahmoodian
end Third
