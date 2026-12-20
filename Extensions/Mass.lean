import Standard
set_option autoImplicit false
namespace Count
open Third
variable {α β : Type}
def mass (l : List α) (f : α → Nat) := (l.map f).sum
@[simp] theorem mz (f : α → Nat) : mass [] f = 0 := rfl
@[simp] theorem mc (x : α) (l : List α) (f : α → Nat) :
    mass (x::l) f = f x + mass l f := by simp [mass]
@[simp] theorem const (l : List α) (c : Nat) : mass l (fun _ => c) = l.length*c := by
  induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]
theorem plus (l : List α) (f g : α → Nat) :
    mass l (fun x => f x + g x) = mass l f + mass l g := by
  induction l <;> simp_all <;> omega
theorem scale (l : List α) (f : α → Nat) (p : Nat) :
    mass l (fun x => f x * p) = mass l f * p := by
  induction l <;> simp_all [Nat.add_mul]
theorem mono {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [mc,mc]
    exact Nat.add_le_add (h _ (by simp)) (ih fun x hx => h _ (by simp [hx]))
theorem exactSum {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    mass l f = mass l g := Nat.le_antisymm (mono fun x hx => Nat.le_of_eq (h x hx))
      (mono fun x hx => Nat.le_of_eq (h x hx).symm)
theorem sub {s l : List α} (hs : s.Sublist l) (f : α → Nat) : mass s f ≤ mass l f := by
  induction hs with
  | slnil => simp
  | cons => rw [mc]; omega
  | cons_cons => rw [mc,mc]; omega
theorem swap (l : List α) (m : List β) (f : α → β → Nat) :
    mass l (fun x => mass m (f x)) = mass m (fun y => mass l (fun x => f x y)) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [mc,plus,ih]
theorem term {l : List α} {a : α} (h : a ∈ l) (f : α → Nat) : f a ≤ mass l f := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [mc]
    rcases List.mem_cons.mp h with rfl|hm
    · omega
    · have := ih hm; omega

noncomputable section
open Classical
def sel (l : List α) (P : α → Prop) := l.filter (fun x => decide (P x))
@[simp] theorem mem {l : List α} {P : α → Prop} {x : α} :
    x ∈ sel l P ↔ x ∈ l ∧ P x := by simp [sel]
theorem splitMass (l : List α) (P : α → Prop) (f : α → Nat) :
    mass (sel l P) f = mass l (fun x => if P x then f x else 0) := by
  induction l with
  | nil => simp [sel]
  | cons x l ih => unfold sel at *; by_cases h : P x <;> simp [h,ih]
theorem number (l : List α) (P : α → Prop) :
    (sel l P).length = mass l (fun x => if P x then 1 else 0) := by
  simpa using splitMass l P (fun _ => 1)
theorem single {l : List α} {P : α → Prop} (nd : l.Nodup)
    (h : ∀ a ∈ l, P a → ∀ b ∈ l, P b → a=b) : (sel l P).length ≤ 1 := by
  have d : (sel l P).Nodup := nd.sublist List.filter_sublist
  have he : ∀ a ∈ sel l P, ∀ b ∈ sel l P, a=b := by simp only [mem]; grind
  generalize sel l P = s at *
  match s with
  | [] => simp
  | [_] => simp
  | a::b::ls =>
    have := he a (by simp) b (by simp)
    subst b
    simp at d

theorem inject {l : List α} {s : List β} (f : α → β) (nd : l.Nodup)
    (onS : ∀ x ∈ l, f x ∈ s)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : l.length ≤ s.length := by
  have d : (l.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {x y} hx hy ne eq => ne (inj _ hx _ hy eq)) nd)
  rw [← List.length_map (f := f)]
  apply d.length_le_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact onS _ hx

abbrev Axis := T → Nat
def deg (H : List T) (A : Axis) (x : Nat) := (sel H (fun t => A t = x)).length
def Sum (n : Nat) := mass (List.range n)
theorem regroup {n : Nat} {H : List T} {A : Axis} (bd : ∀ t ∈ H, A t < n) (f : T → Nat) :
    Sum n (fun x => mass (sel H (fun t => A t = x)) f) = mass H f := by
  unfold Sum
  simp only [splitMass]
  rw [swap]
  apply exactSum
  intro t ht
  have hh : sel (List.range n) (fun x => A t = x) = [A t] := by
    have m : A t ∈ sel (List.range n) (fun x => A t = x) := mem.mpr ⟨List.mem_range.mpr (bd t ht),rfl⟩
    have len := single (P := fun x => A t = x) (List.nodup_range (n := n)) (by grind)
    generalize sel _ _ = l at *
    cases l with
    | nil => simp at m
    | cons a l => simp at len; subst l; simp_all
  have z := splitMass (List.range n) (fun x => A t = x) (fun _ => f t)
  rw [hh] at z
  simpa using z.symm
theorem groupBy {n : Nat} {H : List T} {A : Axis} (bd : ∀ t ∈ H, A t < n) (f : Nat → Nat) :
    mass H (fun t => f (A t)) = Sum n (fun x => deg H A x * f x) := by
  rw [← regroup bd (fun t => f (A t))]
  apply exactSum
  intro x _
  unfold deg
  rw [← const]
  apply exactSum
  intro t ht
  rw [(mem.mp ht).2]
theorem total {n : Nat} {H : List T} {A : Axis} (bd : ∀ t ∈ H, A t < n) :
    Sum n (deg H A) = H.length := by simpa using (groupBy bd (fun _ => 1)).symm
end
end Count
