import Layout
namespace Series
open Third
set_option autoImplicit false
def safe (t : T) := (t.1<27 ∨ 32≤t.1) ∧ (t.2.1<27 ∨ 32≤t.2.1) ∧ (t.2.2<27 ∨ 32≤t.2.2)
def back (q x : Nat) := if x<q then x else 32+(x-q)
theorem safeK : ∀ t ∈ K, (t.1<27 ∧ t.2.1<27 ∧ t.2.2<27) := by native_decide

theorem safePiece (i : Nat) : ∀ t ∈ piece (base i) (pattern i), safe t := by
  intro t ht
  have k : 32 ≤ base i := by unfold base; omega
  have h (e : E) (he : e ∈ edges t) := (pieceShape k (pattern_ok i)
    (List.mem_flatMap.mpr ⟨_,ht,he⟩)).1
  have x := h (0,t.1,t.2.1) (by simp [edges])
  have y := h (1,t.2.1,t.2.2) (by simp [edges])
  simp only [safe,both,fits,tip] at x y ⊢
  omega

theorem restore {q : Nat} (hq : 27≤q) (n : Nat) :
    ((holes pattern n).map (mapT (up q))).map (mapT (back q)) = holes pattern n := by
  have s : ∀ t ∈ holes pattern n, safe t := by
    induction n with
    | zero =>
      intro t ht
      obtain ⟨a,b,c⟩ := safeK _ ht
      exact ⟨.inl a,.inl b,.inl c⟩
    | succ n ih =>
      intro t ht
      exact (List.mem_append.mp ht).elim (safePiece n t) (ih t)
  have eq (x : Nat) (hx : x<27 ∨ 32≤x) : back q (up q x)=x := by
    unfold up back
    repeat' split
    all_goals omega
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (holes pattern n)]
  apply List.map_congr_left
  intro t ht
  obtain ⟨a,b,c⟩ := s t ht
  simp [mapT,eq _ a,eq _ b,eq _ c]

theorem fixedBy {f : Nat → Nat} {l m : List T}
    (pt : ∀ t ∈ l, mapT f t = t)
    (h : (graph l).Perm (graph m)) : m.map (mapT f) = m := by
  have he : ∀ e ∈ graph m, mapE f e = e := by
    intro e he
    obtain ⟨⟨x,y,z⟩,hu,hh⟩ := List.mem_flatMap.mp (h.mem_iff.mpr he)
    have hv := pt _ hu
    simp [mapT] at hv
    simp [edges] at hh
    rcases hh with rfl|rfl|rfl <;> simp [mapE,hv]
  conv => rhs; rw [← List.map_id m]
  apply List.map_congr_left
  rintro ⟨x,y,z⟩ ht
  have a := he (0,x,y) (List.mem_flatMap.mpr ⟨_,ht,by simp [edges]⟩)
  have b := he (1,y,z) (List.mem_flatMap.mpr ⟨_,ht,by simp [edges]⟩)
  simp [mapE] at a b
  simp [mapT,a,b]

theorem moveGraph {x y : List T} (h : (graph x).Perm (graph y)) (f : Nat → Nat) :
    (graph (x.map (mapT f))).Perm (graph (y.map (mapT f))) := by
  rw [renameGraph,renameGraph]
  exact h.map _

def voids (q n : Nat) := (holes pattern n).map (mapT (up q))

theorem rigid {q : Nat} (hq : 27≤q) (n : Nat) : Rigid (voids q n) := by
  intro sol h
  have rem := moveGraph h (back q)
  unfold voids at rem
  rw [restore hq] at rem
  have eq := (unique pattern_ok n _ rem).symm.map (mapT (up q))
  have fix : ∀ t ∈ voids q n, mapT (up q ∘ back q) t = t := by
    have r := restore hq n
    have point {l : List T} (r : (l.map (mapT (up q))).map (mapT (back q)) = l) :
        ∀ t ∈ l.map (mapT (up q)), mapT (up q ∘ back q) t=t := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons,List.cons.injEq] at r
        intro t ht
        rcases List.mem_cons.mp ht with rfl|hh
        · exact congrArg (mapT (up q)) r.1
        · exact ih r.2 _ hh
    exact point r
  have hs := fixedBy fix h
  rw [List.map_map] at eq
  exact eq.trans (.of_eq hs)

theorem flexUp {q n : Nat} {t : T} (hq : 27≤q) (ht : safe t)
    (fl : Flexible (t::holes pattern n)) : Flexible (mapT (up q) t :: voids q n) := by
  obtain ⟨s,hp,hne⟩ := fl
  refine ⟨s.map (mapT (up q)),moveGraph hp _,?_⟩
  intro he
  have fix : ∀ z ∈ t::holes pattern n, mapT (back q ∘ up q) z=z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · rcases z with ⟨x,y,w⟩
      simp only [mapT,Function.comp_apply,up,back,safe,Prod.mk.injEq] at ht ⊢
      repeat' split
      all_goals omega
    · have point {l : List T} (r : l.map (mapT (back q) ∘ mapT (up q)) = l) :
          ∀ t ∈ l, mapT (back q ∘ up q) t=t := by
        induction l with
        | nil => simp
        | cons x l ih =>
          simp only [List.map_cons,List.cons.injEq] at r
          intro v hv
          rcases List.mem_cons.mp hv with rfl|hh
          · exact r.1
          · exact ih r.2 _ hh
      exact point (by simpa only [List.map_map] using restore hq n) _ hm
  have hs := fixedBy fix hp
  change ((t::holes pattern n).map (mapT (up q))).Perm _ at he
  have hh := he.map (mapT (back q))
  rw [List.map_map,List.map_map] at hh
  have hl : (t::holes pattern n).map (mapT (back q ∘ up q)) = t::holes pattern n := by
    simpa using List.map_congr_left (g:=id) fix
  apply hne
  rw [← hl,← hs]
  exact hh
end Series
