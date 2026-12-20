import Panels
namespace Series
open Third
set_option autoImplicit false
def frame (h m q r : Nat) := (rng m).flatMap fun d =>
  (rng m).flatMap fun i => (rng 3).flatMap fun j => patch m h q r d i j

theorem finishPanel (j : Nat) (Z X : List Nat) :
    (stripe j Z Z ++ panel j X X Z).Perm (stripe j (Z ++ X) (Z ++ X)) := by
  have h (L : List Nat) : (stripe j L (Z ++ X)).Perm (stripe j L Z ++ stripe j L X) := by
    unfold stripe
    simp only [List.map_append]
    exact distribute _ _ _
  have he : stripe j (Z ++ X) (Z ++ X) = stripe j Z (Z ++ X) ++ stripe j X (Z ++ X) :=
    List.flatMap_append
  rw [he]
  apply List.Perm.trans _ ((h Z).append (h X)).symm
  unfold panel
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc (stripe j Z X)]
  exact List.perm_append_comm

theorem frameOk {m h q r : Nat} (odd : m%2=1) (hr : r<m) (hq : q=h+r) :
    (target q ++ frame h m q r).Perm (target (q+m*h)) := by
  have f : (frame h m q r).Perm ((rng 3).flatMap fun j =>
      (rng m).flatMap fun d => (rng m).flatMap fun i => patch m h q r d i j) := by
    apply List.Perm.trans _ (swapBind (rng m) (rng 3)
      (fun d j => (rng m).flatMap fun i => patch m h q r d i j))
    exact bindPerm _ fun d _ => swapBind _ _ (patch m h q r d)
  apply ((List.Perm.refl _).append f).trans
  let s := fun j => stripe j (rng q) (rng q)
  apply List.Perm.trans (distribute (rng 3) s (fun j =>
    (rng m).flatMap fun d => (rng m).flatMap fun i => patch m h q r d i j)).symm
  apply bindPerm
  intro j hj
  apply ((outerPanels odd (List.mem_range.mp hj) hr hq).append_left _).trans
  have t := finishPanel j (rng q) (outsideList m h q)
  rw [blocks] at t
  exact t

def port (h c : Nat) := (rng c).map (fun i => h+i)
def goal (h c : Nat) := (rng 3).flatMap fun j => panel j (rng h) (rng h) (port h c)
def loc (m h q d i j x : Nat) :=
  if x<h then q+idx m j i d*h+x else start h d+(x-h)
def put (m h q d i : Nat) (t : T) : T :=
  (loc m h q d i 0 t.1,loc m h q d i 1 t.2.1,loc m h q d i 2 t.2.2)
def push (m h q d i : Nat) (e : E) : E :=
  (e.1,loc m h q d i e.1 e.2.1,loc m h q d i (next e.1) e.2.2)

theorem rename (m h q d i : Nat) (l : List T) :
    graph (l.map (put m h q d i)) = (graph l).map (push m h q d i) := by
  simp only [graph,List.flatMap_map,List.map_flatMap]
  rfl

theorem addr (m h q r d i : Nat) :
    (goal h (wide h r d)).map (push m h q d i) =
      (rng 3).flatMap (patch m h q r d i) := by
  let F := loc m h q d i
  have a (j : Nat) : (rng h).map (F j) = boardPart h q (idx m j i d) := by
    apply List.map_congr_left
    intro x hx
    simp [F,loc,List.mem_range.mp hx]
  have b (j : Nat) : (port h (wide h r d)).map (F j) = rim h r d := by
    simp [port,rim,F,loc,Function.comp_def]
    intros; omega
  have z (j : Nat) (X Y : List Nat) : (stripe j X Y).map (push m h q d i) =
      stripe j (X.map (F j)) (Y.map (F (next j))) := by
    simp [stripe,List.map_flatMap,List.flatMap_map,Function.comp_def,push,F]
  simp only [goal,List.map_flatMap,panel,List.map_append,z,a,b]
  rfl
end Series
