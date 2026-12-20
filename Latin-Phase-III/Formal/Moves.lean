import Sparse
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Third

def switch (a d s t r j : Nat) : List T :=
  if r != s && r != t then channel a d s t else
  let p := 11+4*d
  let v := 19+4*d
  let u := 5+d
  let l := 7+2*d
  let merge : List T := if r == s then
    [(s,0,v),(s,p,0),(t,p,v),(s,p+1,v+1),(u,p,v+1),(u,p+1,v)]
  else [(t,0,v),(t,p,0),(u,p,v),(u,p+1,v+1),(s,p+1,v),(s,p,v+1)]
  let split := [0,1].flatMap fun i =>
    let x := if i == j then u else l+i
    let y := if i == j then l+i else u
    [(x,0,v+2+i),(x,p+2+i,0),(y,p+2+i,v+2+i)]
  (merge ++ split).map (rot a)

def newK (r i j k : Nat) : List T :=
  ([1,2,3,4].flatMap fun x =>
    if x == r then [(x,x,x)] else [(0,x,x),(x,0,x),(x,x,0)]) ++
  switch 0 0 1 2 r i ++ switch 0 1 3 4 r i ++
  switch 1 0 1 3 r j ++ switch 1 1 2 4 r j ++
  switch 2 0 1 4 r k ++ switch 2 1 2 3 r k

def change (ts : List T) (a b c x y z : T) :=
  (((ts.erase a).erase b).erase c) ++ [x,y,z]
def hit (b : T) : T := (32+b.1,34+b.2.1,36+b.2.2)
def shape3 (d e f : T) := K ++ piece 32 d ++ piece 34 e ++ piece 36 f
def alt (d e f b : T) : List T :=
  let (x,y,z) := hit b
  let v := 35-b.2.1
  let w := 37-b.2.2
  let l := 7+2*d.1+b.1
  let m := 7+2*e.2.1+(1-b.2.1)
  let n := 7+2*f.2.2+b.2.2
  let r := 1+2*d.1+e.2.1
  [(0,y,z),(x,0,z),(x,y,0)] ++ newK r b.1 (1-b.2.1) b.2.2 ++
  change (piece 32 d) (x,x,0) (x,0,x) (l,x,x) (x,x,x) (l,0,x) (l,x,0) ++
  change (piece 34 e) (y,y,0) (0,y,v) (y,m,v) (y,y,v) (0,m,v) (y,m,0) ++
  change (piece 36 f) (z,0,z) (0,w,z) (z,w,n) (z,w,z) (z,0,n) (0,w,n)

def good (d e f : T) := (d.1,e.2.1,f.2.2) ∈ evenTypes
instance (d e f : T) : Decidable (good d e f) := inferInstanceAs (Decidable (_ ∈ evenTypes))
def bounded (t : T) := t.1 < 38 ∧ t.2.1 < 38 ∧ t.2.2 < 38
instance (t : T) : Decidable (bounded t) := by unfold bounded; infer_instance
set_option synthInstance.maxSize 4096
theorem moves : ∀ d ∈ oddTypes, ∀ e ∈ oddTypes, ∀ f ∈ oddTypes, good d e f →
    ∀ b ∈ choices, (shape3 d e f).Nodup ∧
    (graph (hit b :: shape3 d e f)).Perm (graph (alt d e f b)) ∧
    hit b ∉ alt d e f b ∧ (∀ t ∈ alt d e f b, bounded t) ∧
    (∀ t ∈ shape3 d e f, bounded t) ∧ bounded (hit b) := by native_decide
end Third


