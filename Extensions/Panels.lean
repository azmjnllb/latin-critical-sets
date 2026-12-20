import Offsets
namespace Series
open Third
set_option autoImplicit false
def stripe (j : Nat) (X Y : List Nat) := X.flatMap fun x => Y.map fun y => (j,x,y)
def boardPart (h q i : Nat) := (rng h).map fun x => q+i*h+x
def start (h d : Nat) := if d=0 then 0 else h+(d-1)
def wide (h r d : Nat) := if d=0 then h else if d≤r then 1 else 0
def rim (h r d : Nat) := (rng (wide h r d)).map fun x => start h d + x
def panel (j : Nat) (X Y Z : List Nat) := stripe j X Y ++ stripe j Z Y ++ stripe j X Z
def patch (m h q r d i j : Nat) :=
  panel j (boardPart h q (idx m j i d)) (boardPart h q (idx m (next j) i d)) (rim h r d)
def outsideList (m h q : Nat) := (rng m).flatMap (boardPart h q)

theorem rims (h r m : Nat) (hr : r<m) : (rng m).flatMap (rim h r) = rng (h+r) := by
  have hh (n : Nat) : (rng (n+1)).flatMap (rim h r) = rng (h+min n r) := by
    induction n with
    | zero => simp [rng,rim,wide,start,List.range_succ]
    | succ n ih =>
      unfold rng at ih ⊢
      rw [List.range_succ,List.flatMap_append,ih,List.flatMap_singleton]
      by_cases a : n+1 ≤ r
      · rw [Nat.min_eq_left a,Nat.min_eq_left (show n ≤ r by omega),← Nat.add_assoc,List.range_succ]
        simp [rim,wide,start,a,rng,List.range_succ]
      · rw [Nat.min_eq_right (show r ≤ n+1 by omega),Nat.min_eq_right (show r ≤ n by omega)]
        simp [rim,wide,rng,a]
  cases m with
  | zero => omega
  | succ m => simpa [Nat.min_eq_right (show r ≤ m by omega)] using hh m

theorem blocks (m h q : Nat) :
    rng q ++ outsideList m h q = rng (q+m*h) := by
  induction m with
  | zero => simp [outsideList,rng]
  | succ m ih =>
    unfold outsideList rng at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← List.append_assoc,ih,
      Nat.succ_mul,← Nat.add_assoc,List.range_add (n:=q+m*h) (m:=h)]
    rfl

theorem stripeLeft (j : Nat) (l : List Nat) (f : Nat → List Nat) (Y : List Nat) :
    (l.flatMap fun i => stripe j (f i) Y) = stripe j (l.flatMap f) Y := by
  simp [stripe,List.flatMap_assoc]
theorem stripeRight (j : Nat) (l : List Nat) (f : Nat → List Nat) (X : List Nat) :
    (l.flatMap fun i => stripe j X (f i)).Perm (stripe j X (l.flatMap f)) := by
  unfold stripe
  rw [show (X.flatMap fun x => (l.flatMap f).map fun y => (j,x,y)) =
    X.flatMap (fun x => l.flatMap fun i => (f i).map fun y => (j,x,y)) by simp [List.map_flatMap]]
  exact swapBind l X (fun i x => (f i).map fun y => (j,x,y))

theorem union3 {α β : Type} (l : List α) (f g k : α → List β) :
    (l.flatMap fun x => f x ++ g x ++ k x).Perm
      (l.flatMap f ++ l.flatMap g ++ l.flatMap k) :=
  (distribute l _ _).trans ((distribute l f g).append_right _)

theorem outerPanels {m h q r j : Nat} (odd : m%2=1) (hj : j<3) (hr : r<m) (hq : q=h+r) :
    ((rng m).flatMap fun d => (rng m).flatMap fun i => patch m h q r d i j).Perm
      (panel j (outsideList m h q) (outsideList m h q) (rng q)) := by
  let L := rng m
  let X := boardPart h q
  let Y := rim h r
  let P := fun d i => stripe j (X (idx m j i d)) (X (idx m (next j) i d))
  let Q := fun d i => stripe j (Y d) (X (idx m (next j) i d))
  let R := fun d i => stripe j (X (idx m j i d)) (Y d)
  have A : (L.flatMap fun d => L.flatMap (P d)).Perm
      (stripe j (outsideList m h q) (outsideList m h q)) := by
    apply (pairPerm odd hj (fun x y => stripe j (X x) (X y))).trans
    unfold outsideList
    rw [← stripeLeft]
    exact bindPerm _ (fun i _ => stripeRight j L X (X i))
  have rimEq : L.flatMap Y = rng q := (rims h r m hr).trans (congrArg rng hq.symm)
  have B : (L.flatMap fun d => L.flatMap (Q d)).Perm (stripe j (rng q) (outsideList m h q)) := by
    rw [← rimEq,← stripeLeft]
    apply bindPerm
    intro d hd
    have v := (idxPerm (List.mem_range.mp hd) (next j)).flatMap_right (fun i => stripe j (Y d) (X i))
    rw [List.flatMap_map] at v
    exact v.trans (stripeRight _ _ X _)
  have C : (L.flatMap fun d => L.flatMap (R d)).Perm (stripe j (outsideList m h q) (rng q)) := by
    rw [← rimEq]
    apply List.Perm.trans _ (stripeRight _ _ _ _)
    apply bindPerm
    intro d hd
    unfold outsideList
    rw [← stripeLeft]
    have v := (idxPerm (List.mem_range.mp hd) j).flatMap_right (fun i => stripe j (X i) (Y d))
    rw [List.flatMap_map] at v
    exact v
  apply List.Perm.trans _ ((A.append B).append C)
  apply List.Perm.trans _ (union3 L (fun d => L.flatMap (P d))
    (fun d => L.flatMap (Q d)) (fun d => L.flatMap (R d)))
  exact bindPerm L fun d _ => union3 L (P d) (Q d) (R d)
end Series
