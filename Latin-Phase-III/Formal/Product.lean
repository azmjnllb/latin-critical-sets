import Global
set_option autoImplicit false
namespace Third
theorem bindPerm {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih (fun x hx => h x (by simp [hx])))

theorem distribute {α β : Type} (l : List α) (f g : α → List β) :
    (l.flatMap (fun x => f x ++ g x)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    apply (ih.append_left _).trans
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem swapBind {α β γ : Type} (l : List α) (r : List β) (f : α → β → List γ) :
    (l.flatMap fun a => r.flatMap (f a)).Perm (r.flatMap fun b => l.flatMap (fun a => f a b)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (distribute r _ _).symm

def target (n : Nat) : Bag :=
  (List.range 3).flatMap fun i => (List.range n).flatMap fun x =>
    (List.range n).map fun y => (i,x,y)
def Latin (n : Nat) (s : List T) := (graph s).Perm (target n)
def expand (e : E) := (List.range 32).flatMap fun x =>
  (List.range 32).map fun y => (e.1,32*e.2.1+x,32*e.2.2+y)
def times (u t : T) : T := (32*u.1+t.1,32*u.2.1+t.2.1,32*u.2.2+t.2.2)
def box (u : T) (ts : List T) := ts.map (times u)
def place (u : T) (e : E) : E :=
  let a := if e.1 == 0 then u.1 else if e.1 == 1 then u.2.1 else u.2.2
  let b := if e.1 == 0 then u.2.1 else if e.1 == 1 then u.2.2 else u.1
  (e.1,32*a+e.2.1,32*b+e.2.2)

theorem boxGraph (u : T) {ts : List T} (h : Latin 32 ts) :
    (graph (box u ts)).Perm ((edges u).flatMap expand) := by
  have he : (target 32).map (place u) = (edges u).flatMap expand := by
    simp only [target,List.map_flatMap,List.map_map]
    rfl
  rw [← he]
  unfold graph box
  rw [List.flatMap_map]
  have hh := h.map (place u)
  unfold graph at hh
  rw [List.map_flatMap] at hh
  exact hh

theorem targetProduct :
    ((target 288).flatMap expand).Perm (target 9216) := by
  have eq : List.range 9216 =
      (List.range 288).flatMap (fun a => (List.range 32).map fun b => 32*a+b) := by native_decide
  unfold target
  rw [eq,List.flatMap_assoc]
  apply bindPerm
  intro i _
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply bindPerm
  intro x _
  simp only [List.flatMap_map,List.map_flatMap,List.map_map,expand,Function.comp_def]
  exact swapBind _ _ (fun y a => (List.range 32).map fun b => (i,32*x+a,32*y+b))

def orderE (a b : E) : Bool :=
  decide (a.1*1000000 + a.2.1*1000 + a.2.2 ≤ b.1*1000000 + b.2.1*1000 + b.2.2)
def cert (n : Nat) (ts : List T) := (graph ts).mergeSort orderE == target n
theorem cert_ok {n : Nat} {ts : List T} (h : cert n ts = true) : Latin n ts := by
  exact (List.mergeSort_perm (graph ts) orderE).symm.trans (.of_eq (eq_of_beq h))

def arms (i : Nat) : List T := [(0,i,i),(i,0,i),(i,i,0)]
def small := [(0,0,0)] ++ ((List.range 287).flatMap fun i => arms (i+1))
def outer := (List.range 287).flatMap fun i =>
  ((List.range 287).filter (fun j => i != j)).map fun j =>
    (i+1,j+1,1+((i+j)*144)%287)
def coarse := small ++ outer
theorem coarseLatin : Latin 288 coarse := by
  apply cert_ok
  native_decide
theorem outerLength : outer.length = 82082 := by native_decide
theorem outerGood : ∀ t ∈ outer, 1 ≤ t.1 ∧ t.1 ≤ 287 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 287 ∧
    1 ≤ t.2.2 ∧ t.2.2 ≤ 287 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by native_decide
end Third
