import BaseGrid
namespace Third
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
def shift (g x : Nat) := if x < 32 then x else 32*g+x
theorem smallTiles : ∀ s ∈ [tableA,tableB,tableC], ∀ t ∈ s,
    t.1 < 32 ∧ t.2.1 < 32 ∧ t.2.2 < 32 := by native_decide

theorem shiftArms (g : Nat) :
    ((arms 1).flatMap fill).map (mapT (shift g)) = (arms (g+1)).flatMap fill := by
  have he : ∀ x < 32, shift g x = x := by intro x hx; simp [shift,hx]
  have hh : ∀ x, shift g (32+x) = 32*(g+1)+x := by
    intro x
    unfold shift
    split <;> omega
  have ht : ∀ s ∈ [tableA,tableB,tableC], ∀ t ∈ s,
      t.1 < 32 ∧ t.2.1 < 32 ∧ t.2.2 < 32 := smallTiles
  have hs : g+1 ≠ 0 := by omega
  simp only [arms,fill,box,tile,beq_iff_eq,hs,reduceCtorEq,ite_true,ite_false,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro t h
    obtain ⟨x,y,z⟩ := ht tableA (by simp) t h
    simp [mapT,times,he _ x,hh]
  · congr 1
    · apply List.map_congr_left
      intro t h
      obtain ⟨x,y,z⟩ := ht tableB (by simp) t h
      simp [mapT,times,he _ y,hh]
    · apply List.map_congr_left
      intro t h
      obtain ⟨x,y,z⟩ := ht tableC (by simp) t h
      simp [mapT,times,he _ z,hh]

theorem h1 (i : Nat) : ∀ t ∈ piece (base i) (pattern i),
      t ∈ (arms (i/16+1)).flatMap fill := by
  have hl : ∀ j : Fin 16, ∀ t ∈ piece (base j.val) (pattern j.val),
      t ∈ (arms 1).flatMap fill := by native_decide
  have pat : pattern (i%16) = pattern i := by
    unfold pattern
    rw [show i%16%4 = i%4 by omega]
  have hs (x : Nat) : shift (i/16) (up (base (i%16)) x) = up (base i) x := by
    unfold shift up base
    repeat' split
    all_goals omega
  have eq : (piece (base (i%16)) (pattern (i%16))).map (mapT (shift (i/16))) =
      piece (base i) (pattern i) := by
    simp only [piece,pat,List.map_map]
    apply List.map_congr_left
    intro t _
    simp [mapT,hs]
  rw [← eq,← shiftArms]
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact List.mem_map.mpr ⟨x,hl ⟨i%16,by omega⟩ _ hx,rfl⟩
theorem hk : ∀ t ∈ K, t ∈ fill (0,0,0) := by native_decide
theorem subsetN (n : Nat) : n ≤ 4592 → holes pattern n ⊆ fringe := by
  induction n with
  | zero =>
    intro _ t ht
    apply List.mem_flatMap.mpr
    exact ⟨(0,0,0),List.mem_append_left _ (by simp),hk t ht⟩
  | succ n ih =>
    intro hn t ht
    rw [holes] at ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp (h1 n t h)
      apply List.mem_flatMap.mpr
      exact ⟨u,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨n/16,List.mem_range.mpr (by omega),hu⟩),hm⟩
    · exact ih (by omega) h
end Third

