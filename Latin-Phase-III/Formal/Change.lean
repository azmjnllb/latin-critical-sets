import Moves
set_option autoImplicit false
namespace Third
def lift (i j k x : Nat) :=
  if x < 32 then x else if x < 34 then base i + (x-32)
  else if x < 36 then base j + (x-34) else base k + (x-36)

theorem liftInj {i j k : Nat} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    {x y : Nat} (hx : x < 38) (hy : y < 38)
    (he : lift i j k x = lift i j k y) : x=y := by
  unfold lift base at he
  repeat' split at he
  all_goals omega

theorem liftT {i j k : Nat} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    {x y : T} (hx : bounded x) (hy : bounded y)
    (he : mapT (lift i j k) x = mapT (lift i j k) y) : x=y := by
  simp only [mapT,Prod.mk.injEq] at he
  exact Prod.ext (liftInj a b c hx.1 hy.1 he.1)
    (Prod.ext (liftInj a b c hx.2.1 hy.2.1 he.2.1) (liftInj a b c hx.2.2 hy.2.2 he.2.2))

theorem mapPieces (i j k : Nat) :
    (shape3 (pattern i) (pattern j) (pattern k)).map (mapT (lift i j k)) =
    K ++ piece (base i) (pattern i) ++ piece (base j) (pattern j) ++ piece (base k) (pattern k) := by
  have k0 : ∀ t ∈ K, t.1 < 32 ∧ t.2.1 < 32 ∧ t.2.2 < 32 := by native_decide
  have h0 : K.map (mapT (lift i j k)) = K := by
    conv => rhs; rw [← List.map_id K]
    apply List.map_congr_left
    intro t ht
    obtain ⟨x,y,z⟩ := k0 _ ht
    simp [mapT,lift,x,y,z]
  have gh : ∀ d ∈ oddTypes, ∀ t ∈ G d, t.1 < 34 ∧ t.2.1 < 34 ∧ t.2.2 < 34 := by native_decide
  have step : ∀ (m u : Nat), (∀ x < 34, lift i j k (up m x) = up (base u) x) →
      (piece m (pattern u)).map (mapT (lift i j k)) = piece (base u) (pattern u) := by
    intro m u h
    unfold piece
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨x,y,z⟩ := gh _ (pattern_ok u) _ ht
    simp only [Function.comp_apply,mapT,h _ x,h _ y,h _ z]
  simp only [shape3,List.map_append,h0]
  rw [step 32 i,step 34 j,step 36 k]
  all_goals
    intro x hx
    unfold lift up
    repeat' split
    all_goals omega

theorem localMove {i j k : Nat} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hi : i < 4592) (hj : j < 4592) (hk : k < 4592)
    (g : good (pattern i) (pattern j) (pattern k))
    (v : T) (hv : v ∈ choices) :
    Flexible (mapT (lift i j k) (hit v) :: holes pattern 4592) := by
  obtain ⟨nd,eq,no,ha,hs,hv'⟩ :=
    moves _ (pattern_ok i) _ (pattern_ok j) _ (pattern_ok k) g v hv
  let ts := shape3 (pattern i) (pattern j) (pattern k)
  let f := mapT (lift i j k)
  have nd' : (ts.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hn he =>
      hn (liftT a b c (hs x hx) (hs y hy) he)) nd
  have hsub : ts.map f ⊆ holes pattern 4592 := by
    unfold ts f
    rw [mapPieces]
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((h|h)|h)|h
    · exact containsK 4592 h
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
end Third

