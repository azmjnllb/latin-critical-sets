import Select
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p a b c : Nat} {H W : List T} {S : T → Prop} {A B C : Axis}
def dest (H : List T) (A B : Axis) (b r : Nat) :=
  (line H A r).flatMap (fun t => if B t=b then [] else (line H B (B t)).erase t)
def bad (H : List T) (S : T → Prop) (A B C : Axis) (b : Nat) (x y : T) :=
  ∃ t, S t ∧ A t=A x ∧ B t=B y ∧ C t ∈ ((line H A (A x) ++ dest H A B b (A x)).map C)

theorem destCost {r : Nat} (h : charge H A B b p r < p) :
    (dest H A B b r).length = charge H A B b p r := by
  unfold dest
  rw [List.length_flatMap]
  change mass _ _ = mass _ _
  apply exactSum
  intro t ht
  have le := term ht (toll H B b p)
  unfold charge at h
  by_cases eq : B t=b
  · simp [eq,toll]
  · simp [toll,eq] at le
    simp only [eq,ite_false,toll]
    rw [List.length_erase_of_mem (inLine.mpr ⟨(inLine.mp ht).1,rfl⟩ : t ∈ line H B (B t))]
    change deg H B (B t) - 1 = _
    omega

theorem relBound {α β : Type} {l : List α} {m : List β} (R : α → β → Prop)
    (nd : l.Nodup) (exist : ∀ x ∈ l, ∃ y ∈ m, R x y)
    (uniq : ∀ x ∈ l, ∀ y ∈ l, ∀ t, R x t → R y t → x=y) :
    l.length ≤ m.length := by
  cases m with
  | nil =>
    have hn : l=[] := by
      cases l with
      | nil => rfl
      | cons a l => obtain ⟨_,h,_⟩ := exist a (by simp); simp at h
    simp [hn]
  | cons a m =>
    let f := fun x => if h : x ∈ l then (exist x h).choose else a
    have hf : ∀ x ∈ l, f x ∈ a::m ∧ R x (f x) := by
      intro x hx
      simp only [f,dite_eq_left hx]
      exact (exist x hx).choose_spec
    exact inject f nd (fun x hx => (hf x hx).1) (fun x hx y hy eq =>
      uniq x hx y hy (f y) (by rw [← eq]; exact (hf x hx).2) (hf y hy).2)

theorem badCount (l : Board n H S A B C) (x : T) (h : charge H A B b p (A x) < p) :
    (sel (chosen n p H W B A C b a c) (bad H S A B C b x)).length ≤ deg H A (A x) + p := by
  let Y := chosen n p H W B A C b a c
  let R := fun (y : T) z => ∃ t, S t ∧ A t=A x ∧ B t=B y ∧ C t=z
  let d := (line H A (A x) ++ dest H A B b (A x)).map C
  have hy : Y.Nodup := l.nd.sublist (List.filter_sublist.trans List.filter_sublist)
  apply Nat.le_trans (m := d.length)
  · apply relBound R (hy.sublist List.filter_sublist)
    · intro y he
      obtain ⟨t,ht,e,f,g⟩ := (mem.mp he).2
      exact ⟨_,g,t,ht,e,f,rfl⟩
    · intro y u z v w i j
      obtain ⟨t,ht,e,f,g⟩ := i
      obtain ⟨r,hr,s,m,o⟩ := j
      have eq := l.ac.inj t r ht hr (e.trans s.symm) (g.trans o.symm)
      obtain ⟨y1,y2⟩ := inLine.mp (mem.mp (mem.mp u).1).1
      obtain ⟨z1,z2⟩ := inLine.mp (mem.mp (mem.mp v).1).1
      exact l.ab.inj _ _ (l.ok _ y1) (l.ok _ z1) (y2.trans z2.symm) (by rw [← f,← m,eq])
  · unfold d
    rw [List.length_map,List.length_append,destCost h]
    exact Nat.add_le_add_left (Nat.le_of_lt h) _

theorem forced (l : Rest n p H W S A B C a b c) {U : T → Prop}
    (u : Lines n U A B C) {x y t : T} (hx : x ∈ chosen n p H W A B C a b c)
    (ht : S t) (ha : A t=A x) (hb : B t=B y) (no : ¬U t)
    (f : ∀ z, S z → ¬U z → z≠t → z ∈ H) (safe : ¬ bad H S A B C b x y)
    (ne : B t ≠ b) : ∃ z, U z ∧ A z=a ∧ B z=b ∧ C z=C x := by
  obtain ⟨x0,_,xc,clean,_⟩ := mem.mp hx
  obtain ⟨mx,xb⟩ := inLine.mp x0
  have sx := l.ok _ mx
  obtain ⟨tx,_,tz⟩ := l.bd _ ht
  obtain ⟨m,hm,ma,mc⟩ := u.ac.find _ _ tx tz
  have mb : B m ≠ B t := by
    intro h
    exact no (l.eq3 m t ma h mc ▸ hm)
  have mB : B m = b := by
    apply Classical.byContradiction
    intro nb
    obtain ⟨i,hi,ia,ib⟩ := l.ab.find _ _ tx (u.bd _ hm).2.1
    obtain ⟨j,hj,jb,jc⟩ := l.bc.find _ _ (u.bd _ hm).2.1 tz
    have im : i ∈ H := by
      apply f _ hi _ (by grind)
      intro ui
      have eq := u.ab.inj _ _ ui hm (ia.trans ma.symm) ib
      have hh := l.ac.inj i t hi ht ia (eq.symm ▸ mc)
      exact no (hh ▸ ui)
    have jm : j ∈ H := by
      apply f _ hj _ (by grind)
      intro uj
      have eq := u.bc.inj _ _ uj hm jb (jc.trans mc.symm)
      have hh := l.ac.inj j t hj ht (eq.symm ▸ ma) jc
      exact no (hh ▸ uj)
    apply safe
    refine ⟨t,ht,ha,hb,List.mem_map.mpr ⟨j,List.mem_append_right _ ?_,jc⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,inLine.mpr ⟨im,ia.trans ha⟩,?_⟩
    rw [ite_eq_right (show B i ≠ b by grind)]
    have ji : j ≠ i := by
      intro eq
      have it := l.ac.inj _ _ hi ht ia (eq ▸ jc)
      exact mb (ib.symm.trans (congrArg B it))
    apply (List.mem_erase_of_ne ji).mpr
    exact inLine.mpr ⟨jm,jb.trans ib.symm⟩
  have nx : ¬U x := by
    intro ux
    have eq := u.ab.inj m x hm ux (ma.trans ha) (mB.trans xb.symm)
    have tX := l.ac.inj _ _ ht sx ha (by rw [← mc,eq])
    exact ne (tX.symm ▸ xb)
  obtain ⟨z,hz,zb,zc⟩ := u.bc.find _ _ (l.bd _ sx).2.1 (l.bd _ sx).2.2
  refine ⟨z,hz,?_,zb.trans xb,zc⟩
  obtain ⟨w,hw,wa,wc⟩ := l.ac.find _ _ (u.bd _ hz).1 (l.bd _ sx).2.2
  have diff : A z ≠ A x := fun eq => nx (l.eq3 z x eq zb zc ▸ hz)
  have mw : w ∈ H := by
    apply f _ hw _ (by grind)
    intro uw
    have eq := u.ac.inj w z uw hz wa (wc.trans zc.symm)
    have eq' := l.bc.inj _ _ hw sx (by rw [eq,zb]) wc
    exact nx (eq' ▸ uw)
  have wb : B w ≠ b := by
    intro eq
    have eq' := l.bc.inj _ _ hw sx (eq.trans xb.symm) wc
    exact diff (wa.symm.trans (congrArg A eq'))
  apply Classical.byContradiction
  intro nz
  have hw' : w ∈ W := by
    rw [l.take]
    exact mem.mpr ⟨mw,by grind⟩
  exact clean (mem.mpr ⟨List.mem_range.mpr (l.bd _ sx).2.2,
    List.length_pos_of_mem (mem.mpr ⟨hw',wc⟩ : w ∈ sel W (fun t => C t=C x))⟩)
end
end Count
