import Assembly
import Change
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Series
open Third
def tileData := ((include_str "tiles.txt").splitOn "\n").map (fun s => s.trimAscii.toString) |>.toArray
def sample (h c : Nat) : List T :=
  let i := (if h=32 then 0 else 3) + (if c=0 then 0 else if c=1 then 1 else 2)
  ((tileData[i]?.getD "").splitOn " ").map fun v =>
    let u := v.toNat?.getD 999999
    (u/4096,u/64%64,u%64)
def pick (h : Nat) (t : T) := decide (t.1<h ∧ t.2.1<h ∧ t.2.2<h)
def keep (h c : Nat) := (sample h c).filter (pick h)
def drop (h c : Nat) := (sample h c).filter fun t => !pick h t
def bits3 (t : T) : T := (t.1%2,t.2.1%2,t.2.2%2)
def proper (t : T) := good (pattern (t.1/2)) (pattern (t.2.1/2)) (pattern (t.2.2/2)) ∧
    bits3 t ∈ choices
instance (t : T) : Decidable (proper t) := by unfold proper; infer_instance
def stamp (h l : Nat) := if l<32 then h+l else l-32
def test (h c : Nat) :=
  (graph (sample h c)).mergeSort orderE == (goal h c).mergeSort orderE &&
  ((keep h c).length+c*h == h*h) && (keep h c).all (fun t => decide (proper t))
def inner (h : Nat) :=
  (rng (h/2)).all fun j => (piece (base j) (pattern j)).all
    (fun t => (drop h h).contains (mapT (stamp h) t))
theorem checkTiles : ∀ h ∈ [32,16], inner h = true ∧
    ∀ c ∈ [0,1,h], test h c = true ∧ (c = h → keep h c = []) := by native_decide
theorem tileSpec {h c : Nat} (hh : h ∈ [32,16]) (hc : c ∈ [0,1,h]) :
    (graph (keep h c ++ drop h c)).Perm (goal h c) ∧
    (keep h c).length+c*h = h*h ∧ ∀ t ∈ keep h c, proper t := by
  have ht := ((checkTiles h hh).2 c hc).1
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ht
  refine ⟨?_,ht.1.2,ht.2⟩
  apply ((List.filter_append_perm (pick h) (sample h c)).flatMap_right edges).trans
  exact (List.mergeSort_perm _ orderE).symm.trans
    ((List.Perm.of_eq ht.1.1).trans (List.mergeSort_perm _ orderE))
end Series

