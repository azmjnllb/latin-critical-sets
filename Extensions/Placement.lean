import Transport
import Centers
set_option autoImplicit false
namespace Series
open Third
variable {m h q r : Nat}
def num (m h : Nat) := m*(h/2)
theorem widthCases (w : h ∈ [32,16]) : h=32 ∨ h=16 := by simpa using w

theorem piecePlace (cfg : Config m h q r) {k : Nat} (small : k < num m h) :
    ∀ t ∈ piece (base k) (pattern k), mapT (up q) t ∈ region m h q r drop := by
  let i := k/(h/2)
  let j := k%(h/2)
  have bd : i<m ∧ j<h/2 ∧ k%4=j%4 ∧ 2*k=i*h+2*j := by
    unfold i j
    unfold num at small
    rcases widthCases cfg.width with rfl|rfl <;> omega
  have pk : pattern k = pattern j := by unfold pattern; rw [bd.2.2.1]
  intro t ht
  have mem0 := (List.all_eq_true.mp (checkTiles h cfg.width).1 j (List.mem_range.mpr bd.2.1))
  unfold piece at ht
  rw [pk] at ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  have nd : mapT (stamp h) (mapT (up (base j)) z) ∈ drop h h :=
    List.contains_iff_mem.mp (List.all_eq_true.mp mem0 _ (List.mem_map.mpr ⟨_,hz,rfl⟩))
  apply List.mem_flatMap.mpr
  refine ⟨0,List.mem_range.mpr (by have := cfg.extra; omega),List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr bd.1,?_⟩⟩
  rw [show wide h r 0=h by simp [wide]]
  refine List.mem_map.mpr ⟨_,nd,?_⟩
  have caps : ∀ d ∈ oddTypes, ∀ z ∈ G d, z.1<34 ∧ z.2.1<34 ∧ z.2.2<34 := by native_decide
  obtain ⟨a,b,c⟩ := caps _ (pattern_ok j) _ hz
  have step (l x : Nat) (hx : x<34) :
      loc m h q 0 i l (stamp h (up (base j) x)) = up q (up (base k) x) := by
    have ide : idx m l i 0 = i := by
      have := bd.1
      have := cfg.extra
      simp [idx,col,sym,add,show i<m by omega,show 0<m by omega]
    unfold loc
    rw [ide]
    simp only [stamp,up,base,start,ite_true]
    repeat' split
    all_goals omega
  simp only [put,mapT,step _ _ a,step _ _ b,step _ _ c]

theorem placed (cfg : Config m h q r) (ce : centerOK q = true) :
    voids q (num m h) ⊆ mat q ++ region m h q r drop := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  suffices h : ∀ k ≤ num m h, t ∈ holes pattern k → mapT (up q) t ∈ mat q ++ region m h q r drop from
    h _ (Nat.le_refl _) ht
  intro k
  induction k with
  | zero =>
    intro _ hm
    obtain ⟨a,b,c⟩ := safeK _ hm
    have eq : mapT (up q) t = t := by
      simp [mapT,up,show t.1<32 by omega,show t.2.1<32 by omega,show t.2.2<32 by omega]
    rw [eq]
    exact List.mem_append_left _ ((centerSpec ce).2 hm)
  | succ k ih =>
    intro hk hm
    rcases List.mem_append.mp hm with u|u
    · exact List.mem_append_right _ (piecePlace cfg hk _ u)
    · exact ih (by omega) u

theorem voidND (hq : 27≤q) (n : Nat) : (voids q n).Nodup := by
  have d : ((voids q n).map (mapT (back q))).Nodup := by
    unfold voids
    rw [restore hq]
    exact holesND n
  exact List.Pairwise.imp (fun hn e => hn (congrArg _ e)) (List.pairwise_map.mp d)
end Series
