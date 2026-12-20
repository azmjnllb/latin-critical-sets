import Residual
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p a b c : Nat} {H W : List T} {S : T → Prop} {A B C : Axis}
def chosen (n p : Nat) (H W : List T) (A B C : Axis) (a b c : Nat) :=
  sel (line H B b) (fun t => A t ≠ a ∧ C t ≠ c ∧ C t ∉ support n W C ∧ charge H A B b p (A t) < p)

theorem Rest.many (l : Rest n p H W S A B C a b c) (hp : 16 ≤ p)
    (big : 4*n ≤ p*p) (few : H.length+9*p ≤ 4*n+8)
    (order : excess n W B ≤ excess n W C) :
    6*p < 2*(chosen n p H W A B C a b c).length := by
  let X := line H B b
  let Y := chosen n p H W A B C a b c
  let P := fun t => C t ∈ support n W C
  let Q := fun t => p ≤ charge H A B b p (A t)
  have dx : X.Nodup := l.nd.sublist List.filter_sublist
  have injA : ∀ x ∈ X, ∀ y ∈ X, A x = A y → x=y := by
    intro x hx y hy eq
    obtain ⟨h,hb⟩ := inLine.mp hx
    obtain ⟨i,ib⟩ := inLine.mp hy
    exact l.ab.inj _ _ (l.ok _ h) (l.ok _ i) eq (hb.trans ib.symm)
  have injC : ∀ x ∈ X, ∀ y ∈ X, C x = C y → x=y := by
    intro x hx y hy eq
    obtain ⟨h,hb⟩ := inLine.mp hx
    obtain ⟨i,ib⟩ := inLine.mp hy
    exact l.bc.inj _ _ (l.ok _ h) (l.ok _ i) (hb.trans ib.symm) eq
  have u : (sel X (fun t => A t=a)).length ≤ 1 := single dx
    (fun x hx ex y hy ey => injA _ hx _ hy (ex.trans ey.symm))
  have v : (sel X (fun t => C t=c)).length ≤ 1 := single dx
    (fun x hx ex y hy ey => injC _ hx _ hy (ex.trans ey.symm))
  have w : (sel X P).length ≤ (support n W C).length :=
    inject C (dx.sublist List.filter_sublist) (fun _ ht => (mem.mp ht).2)
      (fun x hx y hy => injC _ (mem.mp hx).1 _ (mem.mp hy).1)
  let Z := sel (List.range n) (fun r => p ≤ charge H A B b p r)
  have z : (sel X Q).length ≤ Z.length := by
    apply inject A (dx.sublist List.filter_sublist)
    · intro t ht
      exact mem.mpr ⟨List.mem_range.mpr (l.bA t (inLine.mp (mem.mp ht).1).1),(mem.mp ht).2⟩
    · exact fun x hx y hy => injA _ (mem.mp hx).1 _ (mem.mp hy).1
  have count : X.length ≤ Y.length + (sel X (fun t => A t=a)).length +
      (sel X (fun t => C t=c)).length + (sel X P).length + (sel X Q).length := by
    have eq : X.length = mass X (fun _ => 1) := by simp
    rw [eq]
    unfold Y chosen X
    simp only [number,← plus]
    apply mono
    intro t _
    unfold P Q
    grind
  have fees : Z.length * p ≤ excess n W B * p + (W.length + n)*3 := by
    apply Nat.le_trans _ l.fees
    rw [← const]
    exact Nat.le_trans (mono (fun _ h => (mem.mp h).2)) (sub List.filter_sublist _)
  have hl := l.size hp few
  have bo := l.rot.rot.balance
  have db : n ≤ X.length + (p-2) := l.db
  have lin : 5*p + excess n W B ≤ Y.length + Z.length + 5 := by omega
  have h := Nat.mul_le_mul_right p lin
  have m := Nat.mul_le_mul_right p hp
  simp only [Nat.add_mul,Nat.mul_assoc] at h m
  change 6*p < 2*Y.length
  apply Classical.byContradiction
  intro bad
  have f := Nat.mul_le_mul_right p (Nat.le_of_not_lt bad)
  simp only [Nat.mul_assoc] at f
  omega
end
end Count
