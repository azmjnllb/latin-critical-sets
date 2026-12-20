import Change
import Inside
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Third

def blockAt (u x : Nat) := 16*(u-1) + x/2
def lowBits (t : T) : T := (t.1%2,t.2.1%2,t.2.2%2)
theorem patternAt (u x : Nat) : pattern (blockAt u x) = pattern (x/2) := by
  have e : (blockAt u x)%4 = x/2%4 := by unfold blockAt; omega
  unfold pattern
  rw [e]
theorem bulkShape : ∀ t ∈ bulk, t.1 < 32 ∧ t.2.1 < 32 ∧ t.2.2 < 32 ∧
    good (pattern (t.1/2)) (pattern (t.2.1/2)) (pattern (t.2.2/2)) ∧
    lowBits t ∈ choices := by native_decide

theorem essentialAt {u t : T} (hu : u ∈ outer) (ht : t ∈ bulk) :
    Flexible (times u t :: holes pattern 4592) := by
  obtain ⟨r,rr,c,cc,s,ss,rc,rs,cs⟩ := outerGood u hu
  obtain ⟨x,y,z,goodT,bitsT⟩ := bulkShape t ht
  let i := blockAt u.1 t.1
  let j := blockAt u.2.1 t.2.1
  let k := blockAt u.2.2 t.2.2
  have gd : good (pattern i) (pattern j) (pattern k) := by
    unfold i j k
    rw [patternAt,patternAt,patternAt]
    exact goodT
  have ee : times u t = mapT (lift i j k) (hit (lowBits t)) := by
    simp only [times,mapT,hit,lowBits,lift]
    simp only [show ¬32+t.1%2 < 32 by omega,show 32+t.1%2 < 34 by omega,
      show ¬34+t.2.1%2 < 32 by omega,show ¬34+t.2.1%2 < 34 by omega,
      show 34+t.2.1%2 < 36 by omega,show ¬36+t.2.2%2 < 32 by omega,
      show ¬36+t.2.2%2 < 34 by omega,show ¬36+t.2.2%2 < 36 by omega,
      ite_true,ite_false,Prod.mk.injEq]
    unfold i j k base blockAt
    omega
  rw [ee]
  apply localMove _ _ _ _ _ _ gd _ bitsT
  all_goals simp only [i,j,k,blockAt] <;> omega

theorem essential : ∀ t ∈ H, Flexible (t::holes pattern 4592) := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  rw [fillOuter hu] at hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact essentialAt hu hv

theorem lower : ∃ p, Critical 9216 p ∧ 84051968 ≤ p.length := by
  obtain ⟨extra,hp⟩ := isolate (holesND 4592) (subsetN 4592 (by omega))
  have lat : Latin 9216 ((H ++ extra) ++ holes pattern 4592) := by
    apply transfer gridLatin
    unfold grid
    rw [List.append_assoc]
    exact List.perm_append_comm.trans ((hp.trans List.perm_append_comm).append_left H)
  have rig : Rigid (holes pattern 4592) := fun sol h => (unique9216 sol h).symm
  have claim := reduce H extra _ lat rig essential
  rw [Hsize] at claim
  exact claim

/-- 9216 = 96², hence 9216^(3/2) = 96³. -/
theorem counterexample : ∃ (s : Nat) (p : List T),
    0 < s ∧ Critical (s^2) p ∧ (s^2)^2 < p.length + s^3 := by
  obtain ⟨p,h,hp⟩ := lower
  exact ⟨96,p,by decide,h,by omega⟩

#print axioms counterexample
end Third

