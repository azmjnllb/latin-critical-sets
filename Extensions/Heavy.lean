import Axes
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p : Nat} {H : List T} {S : T → Prop} {A B C : Axis}
def line (H : List T) (A : Axis) (x : Nat) := sel H (fun t => A t=x)
@[simp] theorem inLine {t : T} {x : Nat} : t ∈ line H A x ↔ t ∈ H ∧ A t=x := mem
theorem rowMass (l : Board n H S A B C) {x : Nat} (hx : x < n) :
    n ≤ mass (line H A x) (fun t => deg H C (C t)) := by
  let M := (line H A x).flatMap (fun t => line H C (C t))
  have le : List.range n ⊆ M.map B := by
    intro j hj
    obtain ⟨u,hu,v,hv,a,b,c⟩ := l.cross x j hx (List.mem_range.mp hj)
    exact List.mem_map.mpr ⟨v,List.mem_flatMap.mpr ⟨u,inLine.mpr ⟨hu,a⟩,
      inLine.mpr ⟨hv,c.symm⟩⟩,b⟩
  have := List.nodup_range.length_le_of_subset le
  simpa [mass,M,List.length_flatMap,line,deg] using this

theorem permMass {α : Type} {l m : List α} (h : l.Perm m) (g : α → Nat) :
    mass l g = mass m g := by
  induction h <;> simp_all <;> omega

theorem cap {α : Type} {l : List α} {f : α → Nat} (big : n ≤ mass l f)
    (bd : ∀ t ∈ l, f t+p ≤ n) (hp : 2*p ≤ n) :
    2*p ≤ mass l (fun t => min (f t) p) := by
  by_cases h : ∃ t ∈ l, p ≤ f t
  · obtain ⟨t,ht,hf⟩ := h
    have pr := List.perm_cons_erase ht
    have eq (g : α → Nat) : mass l g = g t + mass (l.erase t) g :=
      (permMass pr g).trans (mc _ _ _)
    have b := bd t ht
    rw [eq] at big ⊢
    by_cases d : ∃ x ∈ l.erase t, p ≤ f x
    · obtain ⟨x,hx,he⟩ := d
      have := term hx (fun y => min (f y) p)
      omega
    · have e : mass (l.erase t) (fun t => min (f t) p) = mass (l.erase t) f :=
        exactSum fun x hx => Nat.min_eq_left (by have : ¬ p ≤ f x := fun h => d ⟨_,hx,h⟩; omega)
      omega
  · have e : mass l (fun t => min (f t) p) = mass l f :=
      exactSum fun x hx => Nat.min_eq_left (by have : ¬ p ≤ f x := fun he => h ⟨_,hx,he⟩; omega)
    omega

theorem smallLine (l : Board n H S A B C) (h : H.length < 4*n) :
    ∃ r < n, deg H A r ≤ 3 := by
  apply Classical.byContradiction
  intro bad
  have hh : Sum n (fun _ => 4) ≤ Sum n (deg H A) := by
    apply mono
    intro x hx
    have : ¬ deg H A x ≤ 3 := fun e => bad ⟨x,List.mem_range.mp hx,e⟩
    omega
  rw [total l.bA] at hh
  simp [Sum] at hh
  omega

theorem groupMass {H : List T} (f : T → Nat) (A : Axis) (r : Nat) (p : Nat)
    (le : ∀ t ∈ line H A r, f t ≤ p) :
    mass (line H A r) f ≤ deg H A r*p := by
  have h := mono (g := fun _ => p) le
  simpa [line,deg] using h
def band (H : List T) (A : Axis) (u : List Nat) := sel H (fun t => A t ∈ u)
theorem coverBand (l : Board n H S A B C) (h : H.length < 4*n) :
    ∃ u : List Nat, u.length ≤ 3 ∧ n ≤ (band H C u).length := by
  obtain ⟨r,hr,le⟩ := smallLine l h
  let u := (line H A r).map C
  refine ⟨u,by unfold u; rw [List.length_map]; exact le,?_⟩
  have hsub : List.range n ⊆ (band H C u).map B := by
    intro j hj
    obtain ⟨x,hx,y,hy,a,b,c⟩ := l.cross r j hr (List.mem_range.mp hj)
    exact List.mem_map.mpr ⟨y,mem.mpr ⟨hy,List.mem_map.mpr ⟨x,inLine.mpr ⟨hx,a⟩,c⟩⟩,b⟩
  simpa using List.nodup_range.length_le_of_subset hsub
end
end Count
