import MoveMany
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Series
open Third
variable {m h q r : Nat}
def blk (h a x : Nat) := a*(h/2)+x/2
theorem protect (cfg : Config m h q r) (hq : 27≤q) :
    ∀ t ∈ region m h q r keep, Flexible (t::voids q (num m h)) := by
  intro t ht
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨t,hu,rfl⟩ := List.mem_map.mp hm
  have pos : 0<d := by
    cases d with
    | zero =>
      rw [show wide h r 0 = h by simp [wide], ((checkTiles h cfg.width).2 h (by simp)).2 rfl] at hu
      simp at hu
    | succ => omega
  have aa := List.mem_range.mp ha
  have dd := List.mem_range.mp hd
  let b := col m a d
  let c := sym m a d
  have bb : b<m := idxLt aa dd 1
  have cc : c<m := idxLt aa dd 2
  have sep : a≠b ∧ a≠c ∧ b≠c := separated cfg.odd aa dd pos
  have xyz : t.1<h ∧ t.2.1<h ∧ t.2.2<h := of_decide_eq_true (List.mem_filter.mp hu).2
  obtain ⟨g,hv⟩ := (tileSpec cfg.width (widths d)).2.2 t hu
  let i := blk h a t.1
  let j := blk h b t.2.1
  let k := blk h c t.2.2
  have pat (u x : Nat) : pattern (blk h u x) = pattern (x/2) := by
    unfold pattern
    rw [show blk h u x%4=x/2%4 by unfold blk; rcases widthCases cfg.width with rfl|rfl <;> omega]
  have gd : good (pattern i) (pattern j) (pattern k) := by
    simpa only [i,j,k,pat] using g
  let f : T := (32+a*h+t.1,32+b*h+t.2.1,32+c*h+t.2.2)
  have ee : f = mapT (lift i j k) (hit (bits3 t)) := by
    simp only [f,mapT,hit,bits3,lift]
    simp only [show ¬32+t.1%2 < 32 by omega,show 32+t.1%2 < 34 by omega,
      show ¬34+t.2.1%2 < 32 by omega,show ¬34+t.2.1%2 < 34 by omega,
      show 34+t.2.1%2 < 36 by omega,show ¬36+t.2.2%2 < 32 by omega,
      show ¬36+t.2.2%2 < 34 by omega,show ¬36+t.2.2%2 < 36 by omega,
      ite_true,ite_false,Prod.mk.injEq]
    unfold i j k base blk
    rcases widthCases cfg.width with rfl|rfl <;> omega
  have fl : Flexible (f::holes pattern (num m h)) := by
    rw [ee]
    apply manyMove _ _ _ _ _ _ gd _ hv
    all_goals simp only [i,j,k,blk,num]
    all_goals rcases widthCases cfg.width with rfl|rfl <;> omega
  have sf : safe f := by simp only [safe,f]; omega
  have eq : put m h q d a t = mapT (up q) f := by
    simp only [put,loc,xyz.1,xyz.2.1,xyz.2.2,ite_true,mapT,up,f,
      show idx m 0 a d=a from rfl,show idx m 1 a d=b from rfl,show idx m 2 a d=c from rfl,
      Prod.mk.injEq]
    repeat' split
    all_goals omega
  rw [eq]
  exact flexUp hq sf fl
end Series
