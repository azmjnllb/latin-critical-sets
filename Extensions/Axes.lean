import Mass
namespace Count
open Third
set_option autoImplicit false
variable {n : Nat} {H : List T} {S : T → Prop} {A B C : Axis}
structure Pair (n : Nat) (S : T → Prop) (A B : Axis) : Prop where
  find : ∀ x y, x < n → y < n → ∃ t, S t ∧ A t = x ∧ B t = y
  inj : ∀ x y, S x → S y → A x = A y → B x = B y → x=y
theorem Pair.rev (p : Pair n S A B) : Pair n S B A := by
  constructor
  · intro x y hx hy
    obtain ⟨t,h,a,b⟩ := p.find y x hy hx
    exact ⟨t,h,b,a⟩
  · exact fun x y u v a b => p.inj x y u v b a

structure Lines (n : Nat) (S : T → Prop) (A B C : Axis) : Prop where
  ab : Pair n S A B
  ac : Pair n S A C
  bc : Pair n S B C
  bd : ∀ t, S t → A t < n ∧ B t < n ∧ C t < n

structure Board (n : Nat) (H : List T) (S : T → Prop) (A B C : Axis) : Prop extends Lines n S A B C where
  eq3 : ∀ x y, A x = A y → B x = B y → C x = C y → x=y
  nd : H.Nodup
  ok : ∀ t ∈ H, S t
  change : ∀ t, S t → t ∉ H → ∃ U, Lines n U A B C ∧ ¬U t ∧
    ∀ x, S x → ¬U x → x ≠ t → x ∈ H

theorem Lines.rot (l : Lines n S A B C) : Lines n S B C A :=
  ⟨l.bc,l.ab.rev,l.ac.rev,fun t h => by have := l.bd t h; grind⟩
theorem Lines.flip (l : Lines n S A B C) : Lines n S B A C :=
  ⟨l.ab.rev,l.bc,l.ac,fun t h => by obtain ⟨a,b,c⟩ := l.bd t h; exact ⟨b,a,c⟩⟩
theorem Board.rot (l : Board n H S A B C) : Board n H S B C A := by
  refine ⟨l.toLines.rot,(by intro x y; have := l.eq3 x y; grind),l.nd,l.ok,?_⟩
  intro t h ht
  obtain ⟨U,u,k,f⟩ := l.change t h ht
  exact ⟨U,u.rot,k,f⟩
theorem Board.flip (l : Board n H S A B C) : Board n H S B A C := by
  refine ⟨l.toLines.flip,(by intro x y; have := l.eq3 x y; grind),l.nd,l.ok,?_⟩
  intro t h ht
  obtain ⟨U,u,k,f⟩ := l.change t h ht
  exact ⟨U,u.flip,k,f⟩
theorem Board.bA (l : Board n H S A B C) : ∀ t ∈ H, A t < n :=
  fun t h => (l.bd t (l.ok t h)).1

theorem Board.cross (l : Board n H S A B C) (r j : Nat) (hr : r<n) (hj : j<n) :
    ∃ x ∈ H, ∃ y ∈ H, A x = r ∧ B y = j ∧ C x = C y := by
  obtain ⟨t,h,ha,hb⟩ := l.ab.find r j hr hj
  by_cases ht : t ∈ H
  · exact ⟨t,ht,t,ht,ha,hb,rfl⟩
  obtain ⟨U,u,no,f⟩ := l.change t h ht
  obtain ⟨z,hz,p,q⟩ := u.ab.find r j hr hj
  have hc := (u.bd z hz).2.2
  obtain ⟨x,hx,a,b⟩ := l.ac.find r (C z) hr hc
  obtain ⟨y,hy,c,d⟩ := l.bc.find j (C z) hj hc
  have ne : z ≠ t := fun e => no (e ▸ hz)
  have hx' : ¬U x := by
    intro m
    have eq := u.ac.inj x z m hz (a.trans p.symm) b
    have ht' := l.ab.inj x t hx h (a.trans ha.symm) (by rw [eq,q,hb])
    exact no (ht' ▸ m)
  have hy' : ¬U y := by
    intro m
    have eq := u.bc.inj y z m hz (c.trans q.symm) d
    have ht' := l.ab.inj y t hy h (by rw [eq,p,ha]) (c.trans hb.symm)
    exact no (ht' ▸ m)
  have diff : C t ≠ C z := fun e => ne (l.eq3 z t (p.trans ha.symm) (q.trans hb.symm) e.symm)
  exact ⟨x,f _ hx hx' (by grind),y,f _ hy hy' (by grind),a,c,b.trans d.symm⟩
end Count
