import Heavy
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p : Nat} {H : List T} {S : T → Prop} {A B C : Axis}
theorem bandSlice (l : Board n H S A B C) (u : List Nat) (c : Nat) :
    deg (band H A u) C c ≤ u.length := by
  apply inject A (l.nd.sublist (List.filter_sublist.trans List.filter_sublist))
  · intro x h
    exact (mem.mp (mem.mp h).1).2
  · intro x hx y hy a
    obtain ⟨hx,hc⟩ := mem.mp hx
    obtain ⟨hy,hc'⟩ := mem.mp hy
    exact l.ac.inj x y (l.ok _ (mem.mp hx).1) (l.ok _ (mem.mp hy).1) a (hc.trans hc'.symm)

theorem weighted (l : Board n H S A B C) {u : List Nat} (hu : u.length ≤ 3) :
    mass (band H A u) (fun t => deg H C (C t)) ≤ H.length*3 := by
  have bd : ∀ t ∈ band H A u, C t < n := fun t h => l.rot.rot.bA t (mem.mp h).1
  rw [groupBy bd (deg H C)]
  have e := total l.rot.rot.bA
  unfold Sum at *
  rw [← e,← scale]
  apply mono
  intro x _
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (bandSlice l u x) hu)

def pay (P : Prop) (v : Nat) := if P then v else 0
theorem paid {α : Type} (l : List α) (P : α → Prop) (f : α → Nat) :
    mass l (fun t => pay (P t) (f t)) = mass (sel l P) f := (splitMass l P f).symm
theorem bandCost (l : Board n H S A B C) (h : H.length < 4*n) (p : Nat) :
    mass H (fun t => min (deg H C (C t)) p) + n*p + n*p ≤ H.length*p + 9*p + 6*H.length := by
  obtain ⟨u,hu,ua⟩ := coverBand l.rot h
  obtain ⟨v,hv,vb⟩ := coverBand l.rot.rot h
  let U := fun t => A t ∈ u
  let V := fun t => B t ∈ v
  let d := fun t => deg H C (C t)
  have inter : (sel (band H A u) V).length ≤ 9 := by
    have hi : (sel (band H A u) V).length ≤ (u.flatMap fun x => v.map fun y => (x,y)).length := by
      apply inject (fun t => (A t,B t)) (l.nd.sublist (List.filter_sublist.trans List.filter_sublist))
      · intro x hx
        obtain ⟨ha,hb⟩ := mem.mp hx
        exact List.mem_flatMap.mpr ⟨_,(mem.mp ha).2,List.mem_map.mpr ⟨_,hb,rfl⟩⟩
      · intro x hx y hy he
        exact l.ab.inj _ _ (l.ok _ (mem.mp (mem.mp hx).1).1)
          (l.ok _ (mem.mp (mem.mp hy).1).1) (congrArg Prod.fst he) (congrArg Prod.snd he)
    have hlen : (u.flatMap fun x => v.map fun y => (x,y)).length = u.length*v.length := by
      rw [List.length_flatMap]
      simp only [List.length_map]
      exact const _ _
    rw [hlen] at hi
    exact Nat.le_trans hi (Nat.mul_le_mul hu hv)
  have xx : mass H (fun t => min (d t) p + (pay (U t) p) + (pay (V t) p)) ≤
      mass H (fun t => p + (pay (U t) (pay (V t) p)) +
        (pay (U t) (d t)) + (pay (V t) (d t))) := by
    apply mono
    intro t _
    by_cases a : U t <;> by_cases b : V t <;> simp [pay,a,b] <;> omega
  simp only [plus] at xx
  rw [paid H U (fun _ => p),paid H V (fun _ => p),
    paid H U (fun t => pay (V t) p),paid _ V (fun _ => p),
    paid H U d,paid H V d] at xx
  simp only [const] at xx
  have w := weighted l hu
  have z := weighted l.flip hv
  have i := Nat.mul_le_mul_right p inter
  have j := Nat.mul_le_mul_right p ua
  have k := Nat.mul_le_mul_right p vb
  unfold band at *
  unfold U V d at *
  omega

theorem heavy (l : Board n H S A B C) (_hn : 64 ≤ n) (hp : 14 ≤ p)
    (big : 4*n ≤ (p+2)*(p+2)) (few : H.length+9*(p+2) ≤ 4*n+8) :
    ∃ x < n, n ≤ deg H C x + p := by
  have hh : H.length < 4*n := by omega
  have up := bandCost l hh p
  apply Classical.byContradiction
  intro no
  have r : Sum n (fun _ => 2*p) ≤
      Sum n (fun x => mass (line H A x) (fun t => min (deg H C (C t)) p)) := by
    apply mono
    intro x hx
    apply cap (rowMass l (List.mem_range.mp hx)) _ (by omega)
    intro t ht
    have := l.rot.rot.bA _ (inLine.mp ht).1
    have : ¬ n ≤ deg H C (C t) + p := fun h => no ⟨_,this,h⟩
    omega
  unfold line at r
  rw [regroup l.bA] at r
  unfold Sum at r
  rw [const,List.length_range] at r
  have mul := Nat.mul_le_mul_right p few
  have m := Nat.mul_le_mul_right p hp
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2] at mul m r
  simp only [Nat.add_mul,Nat.mul_add] at big mul
  omega
end
end Count
