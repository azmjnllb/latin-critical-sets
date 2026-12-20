import Critical
set_option autoImplicit false
namespace Third
theorem pieceND {k : Nat} (hk : 32 ≤ k) {d : T} (hd : d ∈ oddTypes) :
    (piece k d).Nodup := by
  have nd : ∀ d ∈ oddTypes, (G d).Nodup := by native_decide
  have inj : ∀ x y, up k x = up k y → x = y := by
    intro x y h
    unfold up at h
    split at h <;> split at h <;> omega
  unfold piece List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (nd d hd)
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ hn he
  simp [mapT] at he
  exact hn (by rw [inj _ _ he.1,inj _ _ he.2.1,inj _ _ he.2.2])

theorem holesND (n : Nat) : (holes pattern n).Nodup := by
  induction n with
  | zero => exact (by native_decide : K.Nodup)
  | succ n ih =>
    have hk : 32 ≤ base n := by unfold base; omega
    rw [holes,List.nodup_append]
    refine ⟨pieceND hk (pattern_ok n),ih,?_⟩
    rintro t ht _ hu rfl
    let e : E := (0,t.1,t.2.1)
    have he : e ∈ edges t := by simp [edges,e]
    have hotE := (pieceShape hk (pattern_ok n) (List.mem_flatMap.mpr ⟨t,ht,he⟩)).2.1
    have coldE := boundH pattern_ok n e (List.mem_flatMap.mpr ⟨t,hu,he⟩)
    simp only [hot,decide_eq_true_eq] at hotE
    omega

theorem containsK (n : Nat) : K ⊆ holes pattern n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => List.mem_append_right _ (ih h)

theorem containsPiece {i n : Nat} (h : i < n) :
    piece (base i) (pattern i) ⊆ holes pattern n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [holes]
    by_cases he : i=n
    · subst i; exact fun _ h => List.mem_append_left _ h
    · exact fun _ h => List.mem_append_right _ (ih (by omega) h)
end Third
