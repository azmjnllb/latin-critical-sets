import Critical
set_option autoImplicit false
namespace Third

/-- Ordinary Latin-square axioms on a ternary relation. -/
structure Square (n : Nat) (S : T → Prop) : Prop where
  bounds : ∀ x y z, S (x,y,z) → x < n ∧ y < n ∧ z < n
  cells : ∀ x y, x < n → y < n → ∃ z, S (x,y,z) ∧ ∀ w, S (x,y,w) → w=z
  rows : ∀ x z, x < n → z < n → ∃ y, S (x,y,z) ∧ ∀ w, S (x,w,z) → w=y
  cols : ∀ y z, y < n → z < n → ∃ x, S (x,y,z) ∧ ∀ w, S (w,y,z) → w=x

def entries (l : List T) (t : T) := t ∈ l
def separate (a b : T) := ∀ e ∈ edges a, e ∉ edges b

theorem productND (a b c : Nat) :
    ((List.range a).flatMap fun i => (List.range b).flatMap fun x =>
      (List.range c).map fun y => (i,x,y)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b h; simp [h]) List.nodup_range
    · apply List.Pairwise.imp _ List.nodup_range
      intro x y hn t ht u hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      simp [hn]
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y hn t ht u hu
    obtain ⟨_,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    simp [hn]

theorem memTarget {n i x y : Nat} : (i,x,y) ∈ target n ↔ i < 3 ∧ x < n ∧ y < n := by
  simp [target,List.mem_flatMap,List.mem_map]
  grind

theorem separateGraph {l : List T} (nd : (graph l).Nodup) :
    l.Nodup ∧ ∀ a ∈ l, ∀ b ∈ l, a ≠ b → separate a b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [graph,List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨hn,hs⟩ := ih nd.2.1
    have h : ∀ y ∈ l, separate x y := by
      intro y hy e he hf
      exact nd.2.2 _ he _ (List.mem_flatMap.mpr ⟨y,hy,hf⟩) rfl
    constructor
    · rw [List.nodup_cons]
      exact ⟨fun hx => h x hx (0,x.1,x.2.1) (by simp [edges]) (by simp [edges]),hn⟩
    · intro a ha b hb ne
      rcases List.mem_cons.mp ha with rfl|ha2 <;> rcases List.mem_cons.mp hb with rfl|hb2
      · exact (ne rfl).elim
      · exact h _ hb2
      · exact fun e he hf => h _ ha2 _ hf he
      · exact hs _ ha2 _ hb2 ne

theorem latinND {n : Nat} {l : List T} (h : Latin n l) : (graph l).Nodup :=
  h.nodup_iff.mpr (productND 3 n n)

theorem toSquare {n : Nat} {l : List T} (h : Latin n l) : Square n (entries l) := by
  have sep := (separateGraph (latinND h)).2
  have get : ∀ i x y, i < 3 → x < n → y < n →
      ∃ t ∈ l, (i,x,y) ∈ edges t := fun i x y hi hx hy =>
    List.mem_flatMap.mp (h.mem_iff.mpr (memTarget.mpr ⟨hi,hx,hy⟩))
  constructor
  · intro x y z ht
    have p : ∀ e ∈ edges (x,y,z), e ∈ target n := fun e he =>
      h.mem_iff.mp (List.mem_flatMap.mpr ⟨_,ht,he⟩)
    have a := memTarget.mp (p (0,x,y) (by simp [edges]))
    have b := memTarget.mp (p (1,y,z) (by simp [edges]))
    exact ⟨a.2.1,a.2.2,b.2.2⟩
  · intro x y hx hy
    obtain ⟨⟨a,b,z⟩,ht,he⟩ := get 0 x y (by decide) hx hy
    simp [edges] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨z,ht,fun w hw => Classical.byContradiction fun ne => ?_⟩
    exact sep _ hw _ ht (by simp [ne]) (0,x,y) (by simp [edges]) (by simp [edges])
  · intro x z hx hz
    obtain ⟨⟨a,y,b⟩,ht,he⟩ := get 2 z x (by decide) hz hx
    simp [edges] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨y,ht,fun w hw => Classical.byContradiction fun ne => ?_⟩
    exact sep _ hw _ ht (by simp [ne]) (2,z,x) (by simp [edges]) (by simp [edges])
  · intro y z hy hz
    obtain ⟨⟨x,a,b⟩,ht,he⟩ := get 1 y z (by decide) hy hz
    simp [edges] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨x,ht,fun w hw => Classical.byContradiction fun ne => ?_⟩
    exact sep _ hw _ ht (by simp [ne]) (1,y,z) (by simp [edges]) (by simp [edges])
end Third

namespace Third
theorem fromSquare {n : Nat} {S : T → Prop} (h : Square n S) :
    ∃ l, Latin n l ∧ entries l = S := by
  classical
  let all := (List.range n).flatMap fun i => (List.range n).flatMap fun x =>
    (List.range n).map fun y => (i,x,y)
  let l := all.filter (fun t => decide (S t))
  have mem : ∀ t, t ∈ l ↔ S t := by
    rintro ⟨x,y,z⟩
    simp only [l,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun ht => ⟨?_,ht⟩⟩
    obtain ⟨a,b,c⟩ := h.bounds _ _ _ ht
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr a,List.mem_flatMap.mpr
      ⟨y,List.mem_range.mpr b,List.mem_map.mpr ⟨z,List.mem_range.mpr c,rfl⟩⟩⟩
  have nd : l.Nodup := (productND n n n).sublist (List.filter_sublist)
  have sep : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → separate a b := by
    rintro ⟨x,y,z⟩ ha ⟨u,v,w⟩ hb hn e he hf
    have a := (mem _).mp ha
    have b := (mem _).mp hb
    obtain ⟨hx,hy,hz⟩ := h.bounds _ _ _ a
    obtain ⟨_,_,cell⟩ := h.cells _ _ hx hy
    obtain ⟨_,_,row⟩ := h.rows _ _ hx hz
    obtain ⟨_,_,col⟩ := h.cols _ _ hy hz
    simp [edges] at he hf
    grind
  have gnd : (graph l).Nodup := by
    unfold graph List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · rintro ⟨x,y,z⟩ _
      simp [edges]
    · exact List.Pairwise.imp_of_mem (fun {a b} ha hb ne x hx y hy eq =>
        sep _ ha _ hb ne _ hx (eq ▸ hy)) nd
  refine ⟨l,(List.perm_ext_iff_of_nodup gnd (productND 3 n n)).mpr ?_,
    funext fun t => propext (mem t)⟩
  rintro ⟨i,x,y⟩
  rw [show ((List.range 3).flatMap fun i => (List.range n).flatMap fun x =>
      (List.range n).map fun y => (i,x,y)) = target n from rfl,memTarget]
  constructor
  · intro hm
    obtain ⟨⟨a,b,c⟩,ht,he⟩ := List.mem_flatMap.mp hm
    have hd := h.bounds _ _ _ ((mem _).mp ht)
    simp [edges] at he
    grind
  · rintro ⟨hi,hx,hy⟩
    apply List.mem_flatMap.mpr
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with rfl|rfl|rfl
    · obtain ⟨z,hz,_⟩ := h.cells x y hx hy
      exact ⟨_,(mem _).mpr hz,by simp [edges]⟩
    · obtain ⟨z,hz,_⟩ := h.cols x y hx hy
      exact ⟨_,(mem _).mpr hz,by simp [edges]⟩
    · obtain ⟨z,hz,_⟩ := h.rows y x hy hx
      exact ⟨_,(mem _).mpr hz,by simp [edges]⟩

def Extends (S : T → Prop) (p : List T) := ∀ t ∈ p, S t

theorem ordinary {n : Nat} {p : List T} (h : Critical n p) :
    p.Nodup ∧ ∃ S, Square n S ∧ Extends S p ∧
      (∀ R, Square n R → Extends R p → S = R) ∧
      (∀ t ∈ p, ∃ R, Square n R ∧ Extends R (p.erase t) ∧ ¬R t) := by
  classical
  obtain ⟨⟨x,hx,hu⟩,hc⟩ := h
  have nd := (List.nodup_append.mp (separateGraph (latinND hx)).1).1
  have unique : ∀ R, Square n R → Extends R p → entries (p ++ x) = R := by
    intro R hr he
    obtain ⟨l,hl,rfl⟩ := fromSquare hr
    obtain ⟨y,hp⟩ := isolate nd (s := l) (fun {t} ht => he _ ht)
    have perm := ((hu y (transfer hl hp)).append_left p).trans hp.symm
    exact funext fun t => propext perm.mem_iff
  refine ⟨nd,_,toSquare hx,fun _ ht => List.mem_append_left _ ht,unique,?_⟩
  intro t ht
  have hLat : Latin n (p.erase t ++ t::x) :=
    transfer hx (((List.perm_cons_erase ht).append_right x).trans List.perm_middle.symm)
  apply Classical.byContradiction
  intro no
  apply hc t ht
  refine ⟨_,hLat,?_⟩
  intro y hy
  have ext : Extends (entries (p.erase t ++ y)) (p.erase t) :=
    fun _ h => List.mem_append_left _ h
  have yes : entries (p.erase t ++ y) t := Classical.byContradiction fun ht' =>
    no ⟨_,toSquare hy,ext,ht'⟩
  have full : Extends (entries (p.erase t ++ y)) p := by
    intro u hu'
    rcases List.mem_cons.mp ((List.perm_cons_erase ht).mem_iff.mp hu') with rfl|hm
    · exact yes
    · exact ext _ hm
  have eq := (unique _ (toSquare hLat) (by
    intro u hu'
    exact ((List.perm_cons_erase ht).mem_iff.mp hu' |> fun h => by
      rcases List.mem_cons.mp h with rfl|h'
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_left _ h'))).symm.trans (unique _ (toSquare hy) full)
  apply (List.perm_append_left_iff (p.erase t)).mp
  apply (List.perm_ext_iff_of_nodup (separateGraph (latinND hLat)).1
    (separateGraph (latinND hy)).1).mpr
  intro u
  exact Iff.of_eq (congrFun eq u)
end Third
