import Tiles
import Mass
namespace Series
open Third Count
set_option autoImplicit false
def region (m h q r : Nat) (layer : Nat → Nat → List T) :=
  (rng m).flatMap fun d => (rng m).flatMap fun i =>
    (layer h (wide h r d)).map (put m h q d i)
structure Config (m h q r : Nat) : Prop where
  odd : m%2=1
  width : h ∈ [32,16]
  extra : r<m
  size : q=h+r
variable {m h q r : Nat}
theorem widths (d : Nat) : wide h r d ∈ [0,1,h] := by
  unfold wide
  repeat' split
  all_goals simp

theorem layout (cfg : Config m h q r) :
    (graph (region m h q r keep ++ region m h q r drop)).Perm (frame h m q r) := by
  let f := fun d i => (keep h (wide h r d)).map (put m h q d i)
  let g := fun d i => (drop h (wide h r d)).map (put m h q d i)
  have e : (region m h q r keep ++ region m h q r drop).Perm
      ((rng m).flatMap fun d => (rng m).flatMap fun i => f d i ++ g d i) :=
    (distribute (rng m) (fun d => (rng m).flatMap (f d)) (fun d => (rng m).flatMap (g d))).symm.trans
      (bindPerm _ fun d _ => (distribute _ (f d) (g d)).symm)
  apply (e.flatMap_right edges).trans
  unfold frame
  rw [List.flatMap_assoc]
  apply bindPerm
  intro d _
  rw [List.flatMap_assoc]
  apply bindPerm
  intro i _
  unfold f g
  rw [← List.map_append]
  have hp := ((tileSpec cfg.width (widths (h:=h) (r:=r) d)).1.map (push m h q d i))
  rw [addr] at hp
  change (graph _).Perm _
  rw [rename]
  exact hp

theorem layoutLatin (cfg : Config m h q r) {L : List T} (latin : Latin q L) :
    Latin (q+m*h) ((L ++ region m h q r drop) ++ region m h q r keep) := by
  rw [List.append_assoc]
  apply transfer (l:=L ++ (region m h q r keep ++ region m h q r drop)) _ (List.perm_append_comm.append_left _)
  apply List.Perm.trans _ (frameOk cfg.odd cfg.extra cfg.size)
  unfold graph
  rw [List.flatMap_append]
  exact latin.append (layout cfg)

theorem lengthBind {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = mass l (fun i => (f i).length) := List.length_flatMap

theorem count (cfg : Config m h q r) :
    (region m h q r keep).length + q*(h*m) = m*(h*h*m) := by
  have w : mass (rng m) (wide h r) = q := by
    have e := congrArg List.length (rims h r m cfg.extra)
    simp only [List.length_flatMap,rim,List.length_map,rng,List.length_range] at e
    exact e.trans cfg.size.symm
  have f (d : Nat) : (((rng m).flatMap fun i =>
      (keep h (wide h r d)).map (put m h q d i)).length) =
      (keep h (wide h r d)).length*m := by
    rw [lengthBind]
    simp [rng,Nat.mul_comm]
  unfold region
  rw [lengthBind,← w,← scale,← plus]
  have hh : m*(h*h*m) = mass (rng m) (fun _ => h*h*m) := by simp [rng]
  rw [hh]
  apply exactSum
  intro d _
  rw [w,f,← Nat.mul_assoc (wide h r d),← Nat.add_mul,(tileSpec cfg.width (widths (r:=r) d)).2.1]
end Series
