import Concentrate
namespace Count
open Third Classical
noncomputable section
set_option autoImplicit false
variable {n p a b c : Nat} {H W : List T} {S : T → Prop} {A B C : Axis}
def joint (H : List T) (A B : Axis) (a b : Nat) :=
  sel H (fun t => A t=a ∧ B t=b)
theorem jointOne (l : Board n H S A B C) (a b : Nat) :
    (joint H A B a b).length ≤ 1 := by
  apply single l.nd
  intro x hx h y hy k
  exact l.ab.inj _ _ (l.ok _ hx) (l.ok _ hy) (h.1.trans k.1.symm) (h.2.trans k.2.symm)

structure Rest (n p : Nat) (H W : List T) (S : T → Prop) (A B C : Axis) (a b c : Nat)
    : Prop extends Board n H S A B C where
  take : W = sel H (fun t => A t≠a ∧ B t≠b ∧ C t≠c)
  da : n ≤ deg H A a + (p-2)
  db : n ≤ deg H B b + (p-2)
  dc : n ≤ deg H C c + (p-2)


theorem Rest.rot (l : Rest n p H W S A B C a b c) : Rest n p H W S B C A b c a := by
  refine ⟨l.toBoard.rot,?_,l.db,l.dc,l.da⟩
  rw [l.take]
  apply congrArg (sel H)
  funext t
  exact propext (by grind)
theorem Rest.flip (l : Rest n p H W S A B C a b c) : Rest n p H W S B A C b a c := by
  refine ⟨l.toBoard.flip,?_,l.db,l.da,l.dc⟩
  rw [l.take]
  apply congrArg (sel H)
  funext t
  exact propext (by grind)

theorem Rest.size (l : Rest n p H W S A B C a b c) (hp : 16 ≤ p) (few : H.length+9*p ≤ 4*n+8) :
    W.length + 6*p ≤ n+5 := by
  have m : W.length + deg H A a + deg H B b + deg H C c ≤
      H.length + (joint H A B a b).length + (joint H B C b c).length + (joint H C A c a).length := by
    rw [l.take]
    unfold deg joint
    simp only [number]
    have hh : H.length = mass H (fun _ => 1) := by simp
    rw [hh]
    simp only [← plus]
    apply mono
    intro t _
    split <;> split <;> split <;> split <;> grind
  have := jointOne l.toBoard a b
  have := jointOne l.toBoard.rot b c
  have := jointOne l.toBoard.rot.rot c a
  have := l.da
  have := l.db
  have := l.dc
  omega

theorem Rest.wb (l : Rest n p H W S A B C a b c) : ∀ t ∈ W, A t < n := by
  rw [l.take]
  exact fun t ht => l.bA t (mem.mp ht).1

theorem Rest.degree (l : Rest n p H W S A B C a b c) (x : Nat) (hx : x ≠ a) :
    deg H A x ≤ deg W A x + 2 := by
  have le : deg H A x ≤ deg W A x + (joint H A B x b).length + (joint H C A c x).length := by
    rw [l.take]
    unfold deg joint
    simp only [number,splitMass,← plus]
    apply mono
    intro t _
    grind
  have := jointOne l.toBoard x b
  have := jointOne l.toBoard.rot.rot c x
  omega

def support (n : Nat) (W : List T) (A : Axis) :=
  sel (List.range n) (fun i => 0 < deg W A i)
def excess (n : Nat) (W : List T) (A : Axis) := Sum n (fun i => deg W A i - 1)

theorem Rest.balance (l : Rest n p H W S A B C a b c) :
    (support n W A).length + excess n W A = W.length := by
  have z := total l.wb
  unfold support excess
  rw [number,← z]
  unfold Sum
  rw [← plus]
  apply exactSum
  intro i _
  split <;> omega

def toll (H : List T) (B : Axis) (b p : Nat) (t : T) :=
  if B t=b then 0 else min p (deg H B (B t)-1)
def charge (H : List T) (A B : Axis) (b p r : Nat) :=
  mass (line H A r) (toll H B b p)

theorem Rest.fees (l : Rest n p H W S A B C a b c) :
    Sum n (charge H A B b p) ≤ excess n W B * p + (W.length + n)*3 := by
  unfold charge line
  rw [regroup l.bA]
  let w := fun x => if x=b then 0 else min p (deg H B x-1)
  change mass H (fun t => w (B t)) ≤ _
  rw [groupBy l.toBoard.rot.bA w]
  have z := total l.rot.wb
  have h : Sum n (fun x => deg W B x + 1) = W.length+n := by
    unfold Sum at *
    rw [plus,z,const,List.length_range,Nat.mul_one]
  unfold excess
  rw [← h]
  unfold Sum
  rw [← scale,← scale,← plus]
  apply mono
  intro x _
  unfold w
  split
  · simp
  · rename_i hx
    have bd := l.rot.degree x hx
    let m := min p (deg H B x-1)
    have h1 : m ≤ p := Nat.min_le_left _ _
    have h2 : m ≤ deg W B x + 1 := Nat.le_trans (Nat.min_le_right _ _) (by omega)
    have k := Nat.mul_le_mul_right m (show deg H B x ≤ deg W B x - 1 + 3 by omega)
    have z1 := Nat.mul_le_mul_left (deg W B x - 1) h1
    rw [Nat.add_mul] at k
    unfold m at *
    omega
end
end Count
