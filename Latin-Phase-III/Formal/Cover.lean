import Std
set_option autoImplicit false
namespace Third
abbrev E := Nat × Nat × Nat
abbrev T := Nat × Nat × Nat
abbrev Bag := List E

def edges (t : T) : Bag :=
  let (x,y,z) := t
  [(0,x,y),(1,y,z),(2,z,x)]
def graph (ts : List T) := ts.flatMap edges

def pool (es : Bag) : List T := es.flatMap fun a =>
  if a.1 == 0 then es.filterMap fun b =>
    if b.1 == 1 && b.2.1 == a.2.2 && es.contains (2,b.2.2,a.2.1)
    then some (a.2.1,a.2.2,b.2.2) else none
  else []

theorem pool_full {t : T} {es : Bag} (h : edges t ⊆ es) : t ∈ pool es := by
  rcases t with ⟨x,y,z⟩
  have a : (0,x,y) ∈ es := h (by simp [edges])
  have b : (1,y,z) ∈ es := h (by simp [edges])
  have c : (2,z,x) ∈ es := h (by simp [edges])
  refine List.mem_flatMap.mpr ⟨(0,x,y),a,?_⟩
  simp only [BEq.rfl,ite_true]
  exact List.mem_filterMap.mpr ⟨(1,y,z),b,by simp [c]⟩

def cut (es : Bag) (t : T) : Bag :=
  (((es.erase (0,t.1,t.2.1)).erase (1,t.2.1,t.2.2)).erase (2,t.2.2,t.1))

theorem cut_ok {es rest : Bag} {t : T} (h : es.Perm (edges t ++ rest)) :
    (cut es t).Perm rest := by
  rcases t with ⟨x,y,z⟩
  simp only [edges,List.cons_append,List.nil_append] at h
  simpa [cut] using (((h.erase (0,x,y)).erase (1,y,z)).erase (2,z,x))

def viable (es : Bag) (t : T) := (edges t).all es.contains

def options (es : Bag) (ts : List T) (e : E) :=
  ts.filter fun t => (edges t).contains e && viable es t

def pivot (need : E → Bool) (es : Bag) (ts : List T) : Option E :=
  let live := ts.filter (viable es)
  let small := fun e => (live.filter (fun t => (edges t).contains e)).length ≤ 1
  match es.find? (fun e => need e && decide (small e)) with
  | none => es.find? need
  | some e => some e

theorem pivot_yes {need : E → Bool} {es : Bag} {ts : List T} {e : E}
    (h : pivot need es ts = some e) : need e = true ∧ e ∈ es := by
  simp only [pivot] at h
  split at h
  · exact ⟨List.find?_some h,List.mem_of_find?_eq_some h⟩
  · rename_i x hx
    cases h
    have hh := List.find?_some hx
    exact ⟨(Bool.and_eq_true _ _ |>.mp hh).1,List.mem_of_find?_eq_some hx⟩

theorem pivot_no {need : E → Bool} {es : Bag} {ts : List T}
    (h : pivot need es ts = none) : es.find? need = none := by
  simp only [pivot] at h
  split at h
  · exact h
  · contradiction

def check (need : E → Bool) (finish : List T → Bag → Bool) (ts : List T) :
    Nat → Bag → List T → Bool
  | 0, _, _ => false
  | n+1, es, acc =>
    match pivot need es ts with
    | none => finish acc es
    | some e => (options es ts e).all fun t => check need finish ts n (cut es t) (t::acc)

theorem sound {need : E → Bool} {finish : List T → Bag → Bool} {ts : List T}
    {fuel : Nat} {es leftover : Bag} {acc sol : List T}
    (test : check need finish ts fuel es acc = true)
    (ok : es.Perm (graph sol ++ leftover))
    (free : ∀ e ∈ leftover, need e = false)
    (touch : ∀ t ∈ sol, ∃ e ∈ edges t, need e = true)
    (all : sol ⊆ ts) :
    ∃ a l, a.Perm (sol ++ acc) ∧ l.Perm leftover ∧ finish a l = true := by
  induction fuel generalizing es acc sol with
  | zero => simp [check] at test
  | succ n ih =>
    rw [check] at test
    cases hp : pivot need es ts with
    | none =>
      have no := List.find?_eq_none.mp (pivot_no hp)
      have eq : sol = [] := by
        cases sol with
        | nil => rfl
        | cons t tl =>
          obtain ⟨e,he,hn⟩ := touch t (by simp)
          have hm : e ∈ es := ok.mem_iff.mpr (by simp [graph,he])
          exact absurd hn (no e hm)
      subst sol
      simp [graph] at ok
      exact ⟨acc,es,by simp,ok,by simpa [hp] using test⟩
    | some e =>
      have hn := (pivot_yes hp).1
      have hm : e ∈ es := (pivot_yes hp).2
      have em : e ∈ graph sol := (List.mem_append.mp (ok.mem_iff.mp hm)).resolve_right
        (fun h => by simp [free e h] at hn)
      obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp em
      have perm := List.perm_cons_erase ht
      have h1 := ok.trans ((perm.flatMap_right edges).append_right leftover)
      simp only [List.flatMap_cons,List.append_assoc] at h1
      have hv : viable es t = true := List.all_eq_true.mpr fun x hx =>
        List.contains_iff_mem.mpr (h1.mem_iff.mpr (List.mem_append_left _ hx))
      have ho : t ∈ options es ts e := List.mem_filter.mpr ⟨all ht,by simp [hv,he]⟩
      rw [hp] at test
      obtain ⟨a,l,ha,hl,hf⟩ := ih (List.all_eq_true.mp test t ho)
        (sol := sol.erase t) (cut_ok h1)
        (fun x hx => touch x (List.erase_subset hx)) (List.erase_subset.trans all)
      refine ⟨a,l,ha.trans ?_,hl,hf⟩
      exact (List.perm_middle.trans (perm.symm.append_right acc))

end Third


