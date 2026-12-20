import Unique
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Third
def mapT (f : Nat → Nat) (t : T) : T := (f t.1,f t.2.1,f t.2.2)
def mapE (f : Nat → Nat) (e : E) : E := (e.1,f e.2.1,f e.2.2)
theorem renameGraph (f : Nat → Nat) (ts : List T) :
    graph (ts.map (mapT f)) = (graph ts).map (mapE f) := by
  simp only [graph,List.flatMap_map,List.map_flatMap]
  rfl

def up (k x : Nat) := if x < 32 then x else k+(x-32)
def down (k x : Nat) := if x < k then x else 32+(x-k)
def tip (x : Nat) := x=0 ∨ (7 ≤ x ∧ x ≤ 10)
def fits (k x : Nat) := tip x ∨ k ≤ x
def both (p : Nat → Prop) (e : E) := p e.2.1 ∧ p e.2.2
def hot (k : Nat) (e : E) := decide (k ≤ e.2.1 ∨ k ≤ e.2.2)
def high (k : Nat) (t : T) := decide (k ≤ t.1 ∨ k ≤ t.2.1 ∨ k ≤ t.2.2)
def piece (k : Nat) (d : T) := (G d).map (mapT (up k))
def base (n : Nat) := 32 + 2*n
def holes (kind : Nat → T) : Nat → List T
  | 0 => K
  | n+1 => piece (base n) (kind n) ++ holes kind n

theorem shape : ∀ d ∈ oddTypes, ∀ e ∈ graph (G d),
    (e.2.1=0 ∨ (7 ≤ e.2.1 ∧ e.2.1 ≤ 10) ∨ 32 ≤ e.2.1) ∧
    (e.2.2=0 ∨ (7 ≤ e.2.2 ∧ e.2.2 ≤ 10) ∨ 32 ≤ e.2.2) ∧
    (32 ≤ e.2.1 ∨ 32 ≤ e.2.2) ∧ e.2.1 < 34 ∧ e.2.2 < 34 := by native_decide
theorem boundK : ∀ e ∈ graph K, e.2.1 < 32 ∧ e.2.2 < 32 := by native_decide
theorem tipsK : ∀ e ∈ graph K,
    (e.2.1=0 ∨ (7 ≤ e.2.1 ∧ e.2.1 ≤ 10)) →
    (e.2.2=0 ∨ (7 ≤ e.2.2 ∧ e.2.2 ≤ 10)) → required e = false := by native_decide
theorem hitK : ∀ t ∈ pool (graph K), ∃ e ∈ edges t, required e = true := by native_decide

theorem pieceShape {k : Nat} (hk : 32 ≤ k) {d : T} (hd : d ∈ oddTypes)
    {e : E} (h : e ∈ graph (piece k d)) :
    both (fits k) e ∧ hot k e = true ∧ e.2.1 < k+2 ∧ e.2.2 < k+2 := by
  unfold piece at h
  rw [renameGraph] at h
  obtain ⟨⟨a,x,y⟩,he,rfl⟩ := List.mem_map.mp h
  have hh := shape d hd _ he
  simp only [mapE,both,fits,tip,hot,decide_eq_true_eq,up] at *
  split <;> split <;> omega

theorem boundH {kind : Nat → T} (hd : ∀ i, kind i ∈ oddTypes)
    (n : Nat) : ∀ e ∈ graph (holes kind n), e.2.1 < base n ∧ e.2.2 < base n := by
  induction n with
  | zero => exact boundK
  | succ n ih =>
    intro e he
    simp only [holes,graph,List.flatMap_append,List.mem_append] at he
    rcases he with h|h
    · have hh := (pieceShape (k := base n) (by unfold base; omega) (hd n) h).2.2
      unfold base at *
      omega
    · have hh := ih e h
      unfold base at *
      omega

theorem unmapPiece {k : Nat} (hk : 32 ≤ k) (d : T) :
    (graph (piece k d)).map (mapE (down k)) = graph (G d) := by
  have h : down k ∘ up k = id := by
    funext x
    simp only [Function.comp_apply,down,up,id_eq]
    split <;> split <;> omega
  unfold piece
  rw [renameGraph,List.map_map]
  have hh : mapE (down k) ∘ mapE (up k) = id := by
    funext e
    have h1 := congrFun h e.2.1
    have h2 := congrFun h e.2.2
    simp [Function.comp] at h1 h2
    simp [mapE,h1,h2]
  rw [hh,List.map_id]

theorem highFits {k : Nat} {t : T} (ht : high k t = true)
    (f : ∀ e ∈ edges t, hot k e = true → both (fits k) e) :
    fits k t.1 ∧ fits k t.2.1 ∧ fits k t.2.2 := by
  rcases t with ⟨x,y,z⟩
  simp [edges,high,hot,both] at *
  grind

theorem coldEdges {k : Nat} {ts : List T}
    (h : ∀ t ∈ ts, high k t = false) : ∀ e ∈ graph ts, hot k e = false := by
  intro e he
  obtain ⟨⟨x,y,z⟩,hm,he⟩ := List.mem_flatMap.mp he
  have ht := h _ hm
  simp [edges,high] at he ht
  rcases he with rfl|rfl|rfl <;> simp [hot] <;> omega
end Third
namespace Third
theorem filterStep {k : Nat} {x y a b : Bag}
    (eq : (x ++ y).Perm (a ++ b))
    (hx : ∀ e ∈ x, hot k e = true)
    (hy : ∀ e ∈ y, hot k e = false)
    (hb : ∀ e ∈ b, hot k e = false) :
    x.Perm (a.filter (hot k)) ∧ y.Perm (a.filter (fun e => !hot k e) ++ b) := by
  constructor
  · have h := eq.filter (hot k)
    rw [List.filter_append,List.filter_append,List.filter_eq_self.mpr hx,
      List.filter_eq_nil_iff.mpr (fun e he => by simp [hy e he]),
      (List.filter_eq_nil_iff (l := b)).mpr (fun e he => by simp [hb e he]),
      List.append_nil,List.append_nil] at h
    exact h
  · have h := eq.filter (fun e => !hot k e)
    rw [List.filter_append,List.filter_append,
      List.filter_eq_nil_iff.mpr (fun e he => by simp [hx e he]),
      List.filter_eq_self.mpr (fun e he => by simp [hy e he]),
      (List.filter_eq_self (l := b)).mpr (fun e he => by simp [hb e he]), List.nil_append] at h
    exact h

theorem detach {k : Nat} (hk : 32 ≤ k) {d : T} (hd : d ∈ oddTypes)
    {ts : List T} (hit : ∀ t ∈ ts, high k t = true)
    (eq : (graph (piece k d)).Perm ((graph ts).filter (hot k))) :
    let cost := (graph ts).filter (fun e => !hot k e)
    let b : Block := ⟨d,ts.map (mapT (down k)),cost⟩
    Valid b ∧ (∀ e ∈ cost, both tip e) ∧ (b.sol.Perm (G d) → ts.Perm (piece k d)) := by
  have fit : ∀ t ∈ ts, fits k t.1 ∧ fits k t.2.1 ∧ fits k t.2.2 := by
    intro t ht
    apply highFits (hit t ht)
    intro e he hotE
    apply (pieceShape hk hd (e := e) ?_).1
    exact eq.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t,ht,he⟩,hotE⟩)
  let cost := (graph ts).filter (fun e => !hot k e)
  have tips : ∀ e ∈ cost, both tip e := by
    intro e he
    obtain ⟨hm,hc⟩ := List.mem_filter.mp he
    obtain ⟨⟨x,y,z⟩,ht,hh⟩ := List.mem_flatMap.mp hm
    have hf := fit _ ht
    simp [edges] at hh
    rcases hh with rfl|rfl|rfl <;> simp [hot,both,tip,fits] at * <;> omega
  have same : cost.map (mapE (down k)) = cost := by
    conv => rhs; rw [← List.map_id cost]
    apply List.map_congr_left
    rintro ⟨a,x,y⟩ he
    have hh := tips _ he
    simp only [both,tip] at hh
    simp [mapE,down,show x < k by omega,show y < k by omega]
  refine ⟨⟨hd,?_,?_⟩,tips,?_⟩
  · change (graph (ts.map (mapT (down k)))).Perm (graph (G d) ++ cost)
    rw [renameGraph]
    have h := ((List.filter_append_perm (hot k) (graph ts)).symm.trans
      (eq.symm.append_right cost)).map (mapE (down k))
    rw [List.map_append,unmapPiece hk,same] at h
    exact h
  · intro t ht
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := List.mem_map.mp ht
    have h := hit _ hm
    simp only [high,decide_eq_true_eq] at h
    simp [mapT,edges,outside,down]
    split <;> split <;> split <;> omega
  · intro hp
    have h := hp.map (mapT (up k))
    have idm : (ts.map (mapT (down k))).map (mapT (up k)) = ts := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id ts]
      apply List.map_congr_left
      rintro ⟨x,y,z⟩ ht
      have h1 : ∀ v, fits k v → up k (down k v) = v := by
        intro v hv
        simp only [fits,tip] at hv
        simp only [up,down]
        split <;> split <;> omega
      obtain ⟨hx,hy,hz⟩ := fit _ ht
      simp only [Function.comp_apply,mapT,id_eq,h1 _ hx,h1 _ hy,h1 _ hz]
    change ((ts.map (mapT (down k))).map (mapT (up k))).Perm _ at h
    rw [idm] at h
    exact h
end Third

