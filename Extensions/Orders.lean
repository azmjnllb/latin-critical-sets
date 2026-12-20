import Family
import Upper
set_option autoImplicit false
namespace Series
open Third
variable {n q l : Nat}
theorem deficit (hn : 2*q≤n) (hl : (n-q)*(n-2*q)≤l) :
    n*n+2*(q*q) ≤ l+3*q*n := by
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_left_comm n 2,Nat.mul_comm n q,
    Nat.mul_left_comm q 2] at hl
  have := Nat.mul_le_mul_left q hn
  rw [Nat.mul_left_comm q 2] at this
  rw [Nat.mul_assoc 3]
  omega

theorem powerTwo : ¬∀ k : Nat, ∀ p, Critical (2^k) p → p.length + 3^k ≤ (2^k)^2 := by
  intro h
  obtain ⟨p,hp,hl⟩ := multiples 1024 (by decide)
  have := h 16 p hp
  omega

theorem allOrders (hn : 2901≤n) :
    ∃ q p, 54≤q ∧ q≤117 ∧ Critical n p ∧ (n-q)*(n-2*q) ≤ p.length ∧
      n*n < (n-q)*(n-2*q)+351*n := by
  let i : Fin 64 := ⟨(n-86)%64,by omega⟩
  let q := 54+i.val
  let m := (n-q)/32
  have eq : q=54+(n-86)%64 := rfl
  have cfg : Config m 32 q (q-32) := by
    unfold m
    exact ⟨by omega,by decide,by omega,by omega⟩
  obtain ⟨p,hp,hl⟩ := productBound cfg (by omega) (extendedOK i)
    (n:=n) (by unfold m; omega)
  refine ⟨q,p,by omega,by omega,hp,hl,?_⟩
  have := deficit (q:=q) (n:=n) (by omega) (Nat.le_refl _)
  have cap := Nat.mul_le_mul_right n (show 3*q≤351 by omega)
  have pos := Nat.mul_pos (show 0<q by omega) (show 0<q by omega)
  omega

theorem linear (hn : 2901≤n) :
    (∀ p, Critical n p → n ≤ n*n-p.length) ∧
    ∃ p, Critical n p ∧ n*n-p.length < 351*n := by
  constructor
  · intro p hp
    have hu := Count.upper (by omega) hp
    rw [Nat.pow_two] at hu
    apply Classical.byContradiction
    intro e
    have hd : n ≤ 4*n-(n*n-p.length) := by omega
    have := Nat.mul_le_mul hd hd
    have := Nat.mul_le_mul_right n (show 324≤n by omega)
    omega
  · obtain ⟨q,p,_,_,hp,hl,he⟩ := allOrders hn
    exact ⟨p,hp,by omega⟩
theorem violation {p : List T} {c : Nat} (hc : c*c≤n) (hl : n*n-p.length < c*n) :
    (n*n-p.length)^2 < n^3 := by
  rw [Nat.pow_two,show n^3=n*n*n by simp [Nat.pow_succ]]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hl hl)
  rw [show c*n*(c*n)=c*c*n*n by ac_rfl]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem large (hn : 123201≤n) :
    ∃ p, Critical n p ∧ (n*n-p.length)^2 < n^3 := by
  obtain ⟨p,hp,hl⟩ := (linear (n:=n) (by omega)).2
  exact ⟨p,hp,violation hn hl⟩

theorem infiniteSeries (k : Nat) (hk : 144≤k) :
    ∃ p, Critical (64*k) p ∧ (64*k*(64*k)-p.length)^2 < (64*k)^3 := by
  obtain ⟨p,hp,hl⟩ := multiples k (by omega)
  have := deficit (n:=64*k) (q:=32) (by omega) hl
  exact ⟨p,hp,violation (c:=96) (by omega) (by omega)⟩

theorem small : ∃ p, Critical 6539 p ∧ 42230320≤p.length ∧
    (6539*6539-p.length)^2 < 6539^3 := by
  obtain ⟨p,hp,hl⟩ := productBound (n:=6539) (h:=16) (r:=11) (m:=407)
    ⟨by decide,by decide,by decide,rfl⟩ (by decide) littleOK rfl
  refine ⟨p,hp,hl,?_⟩
  rw [Nat.pow_two]
  have hd : 6539*6539-p.length ≤ 6539*6539-42230320 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hd hd) (by decide)
end Series
#print axioms Series.small
#print axioms Series.large
#print axioms Series.infiniteSeries
#print axioms Series.powerTwo
