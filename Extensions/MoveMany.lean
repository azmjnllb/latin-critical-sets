import Placement
import Change
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Series
open Third
theorem manyMove {n : Nat} {i j k : Nat} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hi : i < n) (hj : j < n) (hk : k < n)
    (g : good (pattern i) (pattern j) (pattern k))
    (v : T) (hv : v ∈ choices) :
    Flexible (mapT (lift i j k) (hit v) :: holes pattern n) := by
  obtain ⟨nd,eq,no,ha,hs,hv'⟩ :=
    moves _ (pattern_ok i) _ (pattern_ok j) _ (pattern_ok k) g v hv
  let ts := shape3 (pattern i) (pattern j) (pattern k)
  let f := mapT (lift i j k)
  have nd' : (ts.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hn he =>
      hn (liftT a b c (hs x hx) (hs y hy) he)) nd
  have hsub : ts.map f ⊆ holes pattern n := by
    unfold ts f
    rw [mapPieces]
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((h|h)|h)|h
    · exact containsK n h
    · exact containsPiece hi h
    · exact containsPiece hj h
    · exact containsPiece hk h
  have flex : Flexible ((hit v :: ts).map f) := by
    refine ⟨(alt (pattern i) (pattern j) (pattern k) v).map f,?_,?_⟩
    · unfold f
      rw [renameGraph,renameGraph]
      exact eq.map _
    · intro p
      have hm := p.mem_iff.mp (by simp : f (hit v) ∈ (hit v :: ts).map f)
      obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
      exact no ((liftT a b c (ha t ht) hv' he) ▸ ht)
  obtain ⟨rest,p⟩ := isolate nd' hsub
  exact flexPerm (flexAdd flex rest) (p.symm.cons _)
end Series
