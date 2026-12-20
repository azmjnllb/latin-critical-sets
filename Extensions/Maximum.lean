import Orders
namespace Series
open Third
def IsLcs (n l : Nat) := (∃ p, Critical n p ∧ p.length=l) ∧
  ∀ p, Critical n p → p.length≤l
variable {n : Nat}
theorem attain {p : List T} (hp : Critical n p) : ∃ l, IsLcs n l := by
  suffices h : ∀ k : Nat, ∀ s, Critical n s → n*n≤s.length+k → ∃ l, IsLcs n l from
    h (n*n) p hp (by omega)
  intro k
  induction k with
  | zero =>
    intro s hs h
    refine ⟨s.length,⟨s,hs,rfl⟩,?_⟩
    intro t ht
    obtain ⟨x,hx,_⟩ := ht.1
    have := Count.card hx
    rw [List.length_append] at this
    omega
  | succ k ih =>
    intro s hs h
    by_cases e : ∃ t, Critical n t ∧ s.length<t.length
    · obtain ⟨t,ht,hl⟩ := e
      exact ih t ht (by omega)
    · exact ⟨s.length,⟨s,hs,rfl⟩,fun t ht => Nat.le_of_not_gt fun hl => e ⟨t,ht,hl⟩⟩

theorem combined (hn : 2901≤n) :
    ∃ l q, IsLcs n l ∧ 54≤q ∧ q≤117 ∧ (n-q)*(n-2*q)≤l ∧
      (4*n-(n*n-l))^2 < 324*n ∧ n≤n*n-l ∧ n*n-l<351*n := by
  obtain ⟨q,p,a,b,hp,hl,hd⟩ := allOrders hn
  obtain ⟨l,⟨s,hs,rfl⟩,top⟩ := attain hp
  have := top p hp
  exact ⟨_,q,⟨⟨s,hs,rfl⟩,top⟩,a,b,by omega,Count.upper (by omega) hs,
    (linear hn).1 s hs,by omega⟩

theorem gap9216 {p : List T} (hp : Critical 9216 p) : 35137≤9216^2-p.length := by
  have h := Count.upper (by decide) hp
  rw [Nat.pow_two] at h
  apply Classical.byContradiction
  intro e
  have w : 1728 ≤ 4*9216-(9216*9216-p.length) := by omega
  have := Nat.mul_le_mul w w
  omega
end Series
#print axioms Series.combined
#print axioms Series.gap9216
#print axioms Series.allOrders
#print axioms Series.family
#print axioms Series.linear
