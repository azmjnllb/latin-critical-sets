import Product
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Third
def decode (s : String) := ((s.splitOn " ").map fun x => x.toNat?.getD 99).zipIdx |>.map
  fun x => (x.2/32,x.2%32,x.1)
def center := decode (include_str "table0.txt")
def tableA := (decode (include_str "table1.txt")).map (rot 1)
def tableB := (decode (include_str "table2.txt")).map (rot 2)
def tableC := decode (include_str "table3.txt")
def bits (x : Nat) (a : Nat) := (rot ((3-a)%3) (pattern (x/2))).1
def rank (a : Nat) := ((List.range 32).filter (fun x => bits x a == 0)) ++
  ((List.range 32).filter (fun x => bits x a == 1))
def bulk : List T := (List.range 32).flatMap fun i => (List.range 32).map fun j =>
  let z := ((i/16+j/16)%2)*16 + (i+j)%16
  ((rank 0)[i]?.getD 99,(rank 1)[j]?.getD 99,(rank 2)[z]?.getD 99)

def tile (u : T) : List T :=
  if u.1 == 0 then (if u.2.1 == 0 then center else tableA)
  else if u.2.1 == 0 then tableB else if u.2.2 == 0 then tableC else bulk

theorem tileLatin (u : T) : Latin 32 (tile u) := by
  have hh : cert 32 center ∧ cert 32 tableA ∧ cert 32 tableB ∧ cert 32 tableC ∧ cert 32 bulk := by
    native_decide
  apply cert_ok
  unfold tile
  split <;> split <;> try split
  all_goals grind
def fill (t : T) := box t (tile t)
def fringe := small.flatMap fill
def H := outer.flatMap fill
def grid := fringe ++ H
theorem gridLatin : Latin 9216 grid := by
  apply List.Perm.trans _ targetProduct
  apply List.Perm.trans _ (coarseLatin.flatMap_right expand)
  have he : grid = coarse.flatMap fill := by
    unfold grid coarse fringe H
    rw [List.flatMap_append]
  rw [he]
  unfold graph
  rw [List.flatMap_assoc,List.flatMap_assoc]
  exact bindPerm coarse fun u _ => boxGraph u (tileLatin u)

theorem fillOuter {u : T} (hu : u ∈ outer) : fill u = box u bulk := by
  obtain ⟨a,_,b,_,c,_⟩ := outerGood u hu
  simp [fill,tile,show u.1 ≠ 0 by omega,show u.2.1 ≠ 0 by omega,show u.2.2 ≠ 0 by omega]
theorem lenBind {l : List T} {n : Nat} (f : T → List T) (h : ∀ t ∈ l, (f t).length = n) :
    (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x (by simp),ih (by intros; apply h; simp_all),
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem Hsize : H.length = 84051968 := by
  have hb : bulk.length = 1024 := by native_decide
  unfold H
  rw [lenBind (n := 1024) fill (by intro t ht; rw [fillOuter ht]; simp [box,hb]),outerLength]


