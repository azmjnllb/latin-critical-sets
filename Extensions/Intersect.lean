import Escape
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p a b c : Nat} {H W : List T} {S : T → Prop} {A B C : Axis}
theorem collide (l : Rest n p H W S A B C a b c) {x y : T}
    (hx : x ∈ chosen n p H W A B C a b c)
    (hy : y ∈ chosen n p H W B A C b a c) :
    bad H S A B C b x y ∨ bad H S B A C a y x ∨ C x=C y := by
  obtain ⟨mx,_⟩ := inLine.mp (mem.mp hx).1
  obtain ⟨my,_⟩ := inLine.mp (mem.mp hy).1
  obtain ⟨t,ht,ha,hb⟩ := l.ab.find _ _ (l.bA _ mx) (l.flip.bA _ my)
  by_cases bl : t ∈ H
  · exact .inl ⟨t,ht,ha,hb,List.mem_map.mpr ⟨_,List.mem_append_left _ (inLine.mpr ⟨bl,ha⟩),rfl⟩⟩
  obtain ⟨U,u,no,f⟩ := l.change t ht bl
  apply or_iff_not_imp_left.mpr
  intro s
  apply or_iff_not_imp_left.mpr
  intro q
  obtain ⟨v,hv,va,vb,vc⟩ := forced l u hx ht ha hb no f s (by rw [hb]; exact (mem.mp hy).2.1)
  obtain ⟨w,hw,wb,wa,wc⟩ := forced l.flip u.flip hy ht hb ha no f q (by rw [ha]; exact (mem.mp hx).2.1)
  have eq := u.ab.inj v w hv hw (va.trans wa.symm) (vb.trans wb.symm)
  rw [← vc,← wc,eq]

theorem totalBad (l : Rest n p H W S A B C a b c) :
    let X := chosen n p H W A B C a b c
    let Y := chosen n p H W B A C b a c
    mass X (fun x => mass Y (fun y => pay (bad H S A B C b x y) 1)) ≤
    H.length + X.length*p := by
  intro X Y
  have nd : X.Nodup := l.nd.sublist (List.filter_sublist.trans List.filter_sublist)
  have db : mass X (fun x => deg H A (A x)) ≤ H.length := by
    have eq (x : T) : deg H A (A x) = mass H (fun t => pay (A t=A x) 1) := by
      rw [paid,const,Nat.mul_one]
      rfl
    simp only [eq]
    rw [swap]
    have hh : H.length = mass H (fun _ => 1) := by simp
    rw [hh]
    apply mono
    intro t _
    rw [paid,const,Nat.mul_one]
    apply single nd
    intro x hx u y hy v
    obtain ⟨ix,bx⟩ := inLine.mp (mem.mp hx).1
    obtain ⟨iy,by'⟩ := inLine.mp (mem.mp hy).1
    exact l.ab.inj _ _ (l.ok _ ix) (l.ok _ iy) (u.symm.trans v) (bx.trans by'.symm)
  apply Nat.le_trans _ (Nat.add_le_add_right db (X.length*p))
  rw [← const,← plus]
  apply mono
  intro x hx
  rw [paid,const,Nat.mul_one]
  exact badCount l.toBoard _ (mem.mp hx).2.2.2.2

theorem jointBad (l : Rest n p H W S A B C a b c) :
    let X := chosen n p H W A B C a b c
    let Y := chosen n p H W B A C b a c
    X.length*Y.length ≤ (H.length + X.length*p) + (H.length + Y.length*p) + X.length := by
  intro X Y
  have nd : Y.Nodup := l.nd.sublist (List.filter_sublist.trans List.filter_sublist)
  have e : X.length = mass X (fun _ => 1) := by simp
  have le : mass X (fun x => mass Y (fun y => pay (C x=C y) 1)) ≤ X.length := by
    rw [e]
    apply mono
    intro x _
    rw [paid,const,Nat.mul_one]
    apply single nd
    intro y hy u z hz v
    obtain ⟨iy,ay⟩ := inLine.mp (mem.mp hy).1
    obtain ⟨iz,az⟩ := inLine.mp (mem.mp hz).1
    exact l.ac.inj _ _ (l.ok _ iy) (l.ok _ iz) (ay.trans az.symm) (u.symm.trans v)
  have by' := totalBad l.flip
  dsimp only at by'
  rw [swap] at by'
  have t : X.length*Y.length = mass X (fun _ => mass Y (fun _ => 1)) := by simp
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add (totalBad l) by') le)
  rw [t]
  unfold X Y
  simp only [← plus]
  apply mono
  intro x hx
  apply mono
  intro y hy
  have h := collide l hx hy
  unfold pay
  split <;> split <;> split <;> grind

theorem impossible (l : Rest n p H W S A B C a b c) (hp : 16 ≤ p)
    (big : 4*n ≤ p*p) (few : H.length+9*p ≤ 4*n+8)
    (u : excess n W B ≤ excess n W C) (v : excess n W A ≤ excess n W C) : False := by
  have x := l.many hp big few u
  have y := l.flip.many hp big few v
  have le := jointBad l
  let X := (chosen n p H W A B C a b c).length
  let Y := (chosen n p H W B A C b a c).length
  change 6*p < 2*X at x
  change 6*p < 2*Y at y
  change X*Y ≤ H.length + X*p + (H.length + Y*p) + X at le
  have t := Nat.mul_le_mul_left X (Nat.le_of_lt y)
  have s := Nat.mul_le_mul_right Y (Nat.le_of_lt x)
  have r := Nat.mul_le_mul_right p (Nat.le_of_lt x)
  have f := Nat.mul_le_mul_left X hp
  rw [Nat.mul_left_comm X,Nat.mul_left_comm X] at t
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm p Y] at s
  rw [Nat.mul_assoc,Nat.mul_assoc] at r
  rw [Nat.mul_comm X 16] at f
  omega
end
end Count
