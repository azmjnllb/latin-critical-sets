import Critical
set_option autoImplicit false
namespace Series
open Third
abbrev rng := List.range
def add (m a b : Nat) := if a+b < m then a+b else a+b-m
def col (m i d : Nat) := add m i (add m d d)
def sym (m i d : Nat) := add m i d
def idx (m j i d : Nat) :=
  if j=0 then i else if j=1 then col m i d else sym m i d
def next (j : Nat) := if j=2 then 0 else j+1
def step (m j d : Nat) := if j=0 then add m d d else if d=0 then 0 else m-d
variable {m i d j : Nat}
theorem idxLt (hi : i<m) (hd : d<m) (j : Nat) : idx m j i d < m := by
  unfold idx col sym add
  repeat' split
  all_goals omega
theorem stepLt (hd : d<m) (j : Nat) : step m j d < m := by
  unfold step add
  repeat' split
  all_goals omega
theorem offset (hi : i<m) (hd : d<m) (hj : j<3) :
    idx m (next j) i d = add m (idx m j i d) (step m j d) := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [idx,next,step,col,sym,add]
  all_goals repeat' split
  all_goals omega

theorem separated (odd : m%2=1) (_hi : i<m) (hd : d<m) (pos : 0<d) :
    i ≠ col m i d ∧ i ≠ sym m i d ∧ col m i d ≠ sym m i d := by
  unfold col sym add
  repeat' split
  all_goals omega

theorem bij (m : Nat) (f : Nat → Nat) (bd : ∀ x<m, f x<m)
    (inj : ∀ x<m, ∀ y<m, f x=f y → x=y) : ((rng m).map f).Perm (rng m) := by
  have nd : ((rng m).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy ne eq =>
      ne (inj x (List.mem_range.mp hx) y (List.mem_range.mp hy) eq)) List.nodup_range)
  have sub : (rng m).map f ⊆ rng m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bd _ (List.mem_range.mp hi))
  have perm := List.perm_ext_iff_of_nodup nd (List.nodup_range (n:=m))
  apply perm.mpr
  intro x
  refine ⟨fun h => sub h,fun hx => ?_⟩
  apply Classical.byContradiction
  intro no
  have d := List.nodup_cons.mpr ⟨no,nd⟩
  have le := d.length_le_of_subset (l₂ := rng m) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact hx
    · exact sub h)
  simp at le
  omega


theorem idxPerm (hd : d<m) (j : Nat) :
    ((rng m).map fun i => idx m j i d).Perm (rng m) := by
  apply bij _ _ (fun _ hi => idxLt hi hd j)
  intro x hx y hy h
  unfold idx col sym add at h
  repeat' split at h
  all_goals omega

theorem stepPerm (odd : m%2=1) (j : Nat) :
    ((rng m).map (step m j)).Perm (rng m) := by
  apply bij _ _ (fun _ hd => stepLt hd j)
  intro x hx y hy h
  unfold step add at h
  repeat' split at h
  all_goals omega

theorem addPerm (hi : i<m) : ((rng m).map (add m i)).Perm (rng m) := by
  apply bij
  · intro x hx; unfold add; split <;> omega
  · intro x hx y hy h; unfold add at h; repeat' split at h
    all_goals omega

theorem pairPerm {α : Type} (odd : m%2=1) (hj : j<3) (f : Nat → Nat → List α) :
    ((rng m).flatMap fun d => (rng m).flatMap fun i =>
      f (idx m j i d) (idx m (next j) i d)).Perm
    ((rng m).flatMap fun i => (rng m).flatMap (f i)) := by
  have h : ((rng m).flatMap fun d => (rng m).flatMap fun i =>
      f (idx m j i d) (idx m (next j) i d)).Perm
      ((rng m).flatMap fun d => (rng m).flatMap fun x => f x (add m x (step m j d))) := by
    apply bindPerm
    intro d hd
    have p := (idxPerm (List.mem_range.mp hd) j).flatMap_right (fun x => f x (add m x (step m j d)))
    rw [List.flatMap_map] at p
    apply List.Perm.trans _ p
    apply bindPerm
    intro i hi
    rw [offset (List.mem_range.mp hi) (List.mem_range.mp hd) hj]
  apply h.trans
  apply (swapBind (rng m) (rng m) (fun d x => f x (add m x (step m j d)))).trans
  apply bindPerm
  intro i hi
  have p := ((stepPerm odd j).map (add m i)).trans (addPerm (List.mem_range.mp hi))
  simpa only [List.flatMap_map] using p.flatMap_right (f i)
end Series
