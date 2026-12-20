import Cover
set_option autoImplicit false
namespace Third
def rot (a : Nat) (x : T) : T :=
  match a with
  | 0 => x
  | 1 => (x.2.2,x.1,x.2.1)
  | _ => (x.2.1,x.2.2,x.1)

def channel (a d s t : Nat) : List T :=
  let p := 11+4*d
  let v := 19+4*d
  let u := 5+d
  let l := 7+2*d
  ([(u,0,v),(u,p,0),(t,p,v),(u,p+1,v+1),(s,p+1,v),(s,p,v+1),
    (l,0,v+2),(l,p+2,0),(u,p+2,v+2),
    (l+1,0,v+3),(l+1,p+3,0),(u,p+3,v+3)] : List T).map (rot a)

def K : List T :=
  ([1,2,3,4].flatMap fun x => [(0,x,x),(x,0,x),(x,x,0)]) ++
  channel 0 0 1 2 ++ channel 0 1 3 4 ++
  channel 1 0 1 3 ++ channel 1 1 2 4 ++
  channel 2 0 1 4 ++ channel 2 1 2 3

def oddTypes : List T := [(0,0,1),(0,1,0),(1,0,0),(1,1,1)]
def evenTypes : List T := [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
def choices : List T := evenTypes ++ oddTypes

def G (d : T) : List T :=
  let a := 7+2*d.1
  let b := 7+2*d.2.1
  let c := 7+2*d.2.2
  [(a,32,32),(a+1,33,33),(0,32,33),(0,33,32),
   (32,0,32),(33,0,33),(33,b,32),(32,b+1,33),
   (32,32,0),(33,33,0),(32,33,c),(33,32,c+1)]

def ring (e i : T) : Bag :=
  let a := 7+2*e.1+i.1
  let b := 7+2*e.2.1+i.2.1
  let c := 7+2*e.2.2+i.2.2
  [(0,a,0),(2,0,a),(0,0,b),(1,b,0),(1,0,c),(2,c,0)]
def rings := evenTypes.flatMap fun e => choices.map (ring e)
def required (e : E) := !(rings.any fun r => r.contains e)
def centralOK (a : List T) (l : Bag) :=
  (l.isEmpty && decide (a.Perm K)) || rings.any (fun r => decide (l.Perm r))
def centerTest := check required centralOK (pool (graph K)) 85 (graph K) []
def outside (e : E) := decide (32 ≤ e.2.1 ∨ 32 ≤ e.2.2)
def localOK (d : T) (a : List T) (_ : Bag) := decide (a.Perm (G d))
def localTest (d : T) (r : Bag) :=
  let b := graph (G d) ++ r
  check outside (localOK d) (pool b) 13 b []

theorem testOutside : (oddTypes.all fun d => ([] :: rings).all (localTest d)) = true := by
  native_decide
theorem testCenter : centerTest = true := by native_decide
end Third
