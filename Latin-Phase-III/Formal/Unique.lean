import Parts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Third

theorem complete {need : E → Bool} {finish : List T → Bag → Bool}
    {fuel : Nat} {es rem : Bag} {sol : List T}
    (test : check need finish (pool es) fuel es [] = true)
    (ok : es.Perm (graph sol ++ rem))
    (free : ∀ e ∈ rem, need e = false)
    (touch : ∀ t ∈ sol, ∃ e ∈ edges t, need e = true) :
    ∃ a l, a.Perm sol ∧ l.Perm rem ∧ finish a l = true := by
  have hs : sol ⊆ pool es := by
    intro t ht
    apply pool_full
    intro e he
    exact ok.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,he⟩))
  simpa using sound test ok free touch hs

theorem partsCenter {sol : List T} {rem : Bag}
    (ok : (graph K).Perm (graph sol ++ rem))
    (free : ∀ e ∈ rem, required e = false)
    (touch : ∀ t ∈ sol, ∃ e ∈ edges t, required e = true) :
    (sol.Perm K ∧ rem = []) ∨ ∃ r ∈ rings, rem.Perm r := by
  obtain ⟨a,l,ha,hl,h⟩ := complete (finish := centralOK) (fuel := 85) testCenter ok free touch
  simp only [centralOK,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,
    List.any_eq_true] at h
  rcases h with ⟨h1,h2⟩|⟨r,hr,hp⟩
  · exact .inl ⟨ha.symm.trans h2,by subst l; exact hl.symm.eq_nil⟩
  · exact .inr ⟨r,hr,hl.symm.trans hp⟩

theorem noRingOutside : ∀ r ∈ ([] :: rings), ∀ e ∈ r, outside e = false := by
  native_decide

theorem partsOutside {d : T} (hd : d ∈ oddTypes) {sol : List T} {paid r spare : Bag}
    (hr : r ∈ ([] :: rings)) (sub : r.Perm (paid ++ spare))
    (ok : (graph sol).Perm (graph (G d) ++ paid))
    (touch : ∀ t ∈ sol, ∃ e ∈ edges t, outside e = true) :
    sol.Perm (G d) ∧ paid = [] := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp testOutside d hd) r hr
  have eq : (graph (G d) ++ r).Perm (graph sol ++ spare) := by
    apply (sub.append_left _).trans
    rw [← List.append_assoc]
    exact ok.symm.append_right _
  have free : ∀ e ∈ spare, outside e = false := fun e he =>
    noRingOutside r hr e (sub.mem_iff.mpr (List.mem_append_right _ he))
  obtain ⟨a,l,ha,_,h⟩ := complete (need := outside) (finish := localOK d) (fuel := 13)
    test eq free touch
  have hp : sol.Perm (G d) := ha.symm.trans (of_decide_eq_true h)
  have hq := (hp.flatMap_right edges).symm.trans ok
  have hs : (graph (G d) ++ []).Perm (graph (G d) ++ paid) := by rw [List.append_nil]; exact hq
  exact ⟨hp,((List.perm_append_left_iff _).mp hs).symm.eq_nil⟩

structure Block where
  kind : T
  sol : List T
  paid : Bag
def Valid (b : Block) := b.kind ∈ oddTypes ∧
    (graph b.sol).Perm (graph (G b.kind) ++ b.paid) ∧
    ∀ t ∈ b.sol, ∃ e ∈ edges t, outside e = true

theorem extract {α : Type} (f : α → Bag) {b : α} {bs : List α} (h : b ∈ bs) :
    ∃ spare, (bs.flatMap f).Perm (f b ++ spare) := by
  classical
  exact ⟨(bs.erase b).flatMap f,by simpa only [List.flatMap_cons] using (List.perm_cons_erase h).flatMap_right f⟩

theorem assembled (sol : List T) (bs : List Block)
    (ok : (graph K).Perm (graph sol ++ bs.flatMap Block.paid))
    (free : ∀ e ∈ bs.flatMap Block.paid, required e = false)
    (touch : ∀ t ∈ sol, ∃ e ∈ edges t, required e = true)
    (valid : ∀ b ∈ bs, Valid b) :
    sol.Perm K ∧ ∀ b ∈ bs, b.sol.Perm (G b.kind) ∧ b.paid = [] := by
  obtain ⟨r,hr,hp⟩ : ∃ r ∈ ([] :: rings), r.Perm (bs.flatMap Block.paid) := by
    rcases partsCenter ok free touch with ⟨_,h⟩|⟨r,hr,h⟩
    · exact ⟨[],by simp,by rw [h]⟩
    · exact ⟨r,by simp [hr],h.symm⟩
  have loc : ∀ b ∈ bs, b.sol.Perm (G b.kind) ∧ b.paid = [] := by
    intro b hb
    obtain ⟨d,eq,ht⟩ := valid b hb
    obtain ⟨s,hs⟩ := extract Block.paid hb
    exact partsOutside d hr (hp.trans hs) eq ht
  refine ⟨?_,loc⟩
  have nil : bs.flatMap Block.paid = [] := by
    simp only [List.flatMap_eq_nil_iff]
    exact fun b hb => (loc b hb).2
  rcases partsCenter ok free touch with ⟨h,_⟩|⟨r,hr,h⟩
  · exact h
  · rw [nil] at h
    have hn : [] ∉ rings := by native_decide
    exact (hn (h.symm.eq_nil ▸ hr)).elim
#print axioms assembled
end Third

