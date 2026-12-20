import Product
set_option autoImplicit false
namespace Third
def Rigid (x : List T) := ∀ y, (graph x).Perm (graph y) → x.Perm y
def Flexible (x : List T) := ∃ y, (graph x).Perm (graph y) ∧ ¬ x.Perm y
def UniqueCompletion (n : Nat) (p : List T) :=
  ∃ x, Latin n (p ++ x) ∧ ∀ y, Latin n (p ++ y) → x.Perm y
def Critical (n : Nat) (p : List T) :=
  UniqueCompletion n p ∧ ∀ h ∈ p, ¬ UniqueCompletion n (p.erase h)

theorem transfer {n : Nat} {l l' : List T} (h : Latin n l) (p : l.Perm l') :
    Latin n l' := (p.symm.flatMap_right edges).trans h

theorem LatinPair {n : Nat} {p x : List T} (h : Latin n (p ++ x)) :
    UniqueCompletion n p ↔ Rigid x := by
  have he : ∀ y, Latin n (p ++ y) ↔ (graph x).Perm (graph y) := by
    intro y
    rw [← List.perm_append_left_iff (graph p)]
    unfold Latin graph at *
    rw [List.flatMap_append] at h ⊢
    exact ⟨fun hy => h.trans hy.symm, fun hs => hs.symm.trans h⟩
  constructor
  · rintro ⟨z,_,hz⟩ y hy
    exact (hz x h).symm.trans (hz y ((he y).mpr hy))
  · exact fun hx => ⟨x,h,fun y hy => hx y ((he y).mp hy)⟩

theorem flexAdd {l : List T} (h : Flexible l) (s : List T) : Flexible (l ++ s) := by
  obtain ⟨y,hp,hq⟩ := h
  refine ⟨y ++ s,?_,fun eq => hq ((List.perm_append_right_iff _).mp eq)⟩
  simp only [graph,List.flatMap_append]
  exact hp.append_right _

theorem flexPerm {x y : List T} (h : Flexible x) (p : x.Perm y) : Flexible y := by
  obtain ⟨z,hz,hn⟩ := h
  exact ⟨z,(p.symm.flatMap_right edges).trans hz,fun h => hn (p.trans h)⟩

theorem isolate {l s : List T} (hn : l.Nodup) (hs : l ⊆ s) :
    ∃ z, s.Perm (l ++ z) := by
  induction l generalizing s with
  | nil => exact ⟨s,.rfl⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have h : l ⊆ s.erase a := by
      intro x hx
      have he : x ≠ a := by intro eq; subst x; exact ha hx
      exact (List.mem_erase_of_ne he).mpr (hs (by simp [hx]))
    obtain ⟨z,hz⟩ := ih hl h
    exact ⟨z,(List.perm_cons_erase (hs (by simp : a ∈ a::l))).trans (hz.cons a)⟩

theorem reduce {n : Nat} (kept extra blanks : List T)
    (lat : Latin n ((kept ++ extra) ++ blanks))
    (rig : Rigid blanks)
    (ess : ∀ t ∈ kept, Flexible (t::blanks)) :
    ∃ p, Critical n p ∧ kept.length ≤ p.length := by
  classical
  by_cases cut : ∃ t ∈ extra, Rigid (t::blanks)
  · obtain ⟨t,ht,hx⟩ := cut
    have move : ((kept ++ extra) ++ blanks).Perm ((kept ++ extra.erase t) ++ t::blanks) := by
      rw [List.append_assoc,List.append_assoc]
      apply List.Perm.append_left
      exact ((List.perm_cons_erase ht).append_right blanks).trans List.perm_middle.symm
    refine reduce kept (extra.erase t) (t::blanks) (transfer lat move) hx ?_
    intro h hh
    have hf := flexAdd (ess h hh) [t]
    apply flexPerm hf
    simp only [List.cons_append]
    exact (List.perm_append_comm.cons h)
  · refine ⟨kept ++ extra,⟨(LatinPair lat).mpr rig,?_⟩,by simp⟩
    intro t ht hu
    have pp := (List.perm_cons_erase ht).append_right blanks
    have hl : Latin n (((kept ++ extra).erase t) ++ t::blanks) :=
      transfer lat (pp.trans List.perm_middle.symm)
    have hr := (LatinPair hl).mp hu
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨z,hp,hq⟩ := ess t h
      exact hq (hr _ hp)
    · exact cut ⟨t,h,hr⟩
termination_by extra.length
decreasing_by rw [List.length_erase_of_mem ht]; have := List.length_pos_of_mem ht; omega
end Third
