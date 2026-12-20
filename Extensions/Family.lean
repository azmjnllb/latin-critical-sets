import Protect
set_option autoImplicit false
namespace Series
open Third
variable {m h q r n : Nat}
theorem productBound (cfg : Config m h q r) (hq : 27≤q) (ce : centerOK q = true)
    (hn : n=q+m*h) : ∃ p, Critical n p ∧ (n-q)*(n-2*q) ≤ p.length := by
  subst n
  obtain ⟨extra,hp⟩ := isolate (voidND hq _) (placed cfg ce)
  have lat : Latin (q+m*h) ((region m h q r keep ++ extra) ++ voids q (num m h)) := by
    apply transfer (layoutLatin cfg (centerSpec ce).1)
    rw [List.append_assoc (region m h q r keep)]
    exact List.perm_append_comm.trans ((hp.trans List.perm_append_comm).append_left _)
  obtain ⟨p,hp,hl⟩ := reduce _ extra _ lat (rigid hq _) (protect cfg hq)
  refine ⟨p,hp,?_⟩
  have hc := count cfg
  rw [show m*(h*h*m) = m*h*(m*h) by ac_rfl, Nat.mul_comm h m, Nat.mul_comm q (m*h)] at hc
  rw [show q+m*h-q=m*h by omega,show q+m*h-2*q=m*h-q by omega,Nat.mul_sub]
  omega

theorem family (odd : m%2=1) :
    ∃ p, Critical (32*(m+1)) p ∧ (32*(m+1)-32)*(32*(m+1)-64) ≤ p.length :=
  productBound (m:=m) (h:=32) (r:=0) ⟨odd,by decide,by omega,rfl⟩ (by decide) baseOK (by omega)

theorem multiples (k : Nat) (hk : 0<k) :
    ∃ p, Critical (64*k) p ∧ (64*k-32)*(64*k-64) ≤ p.length := by
  rw [show 64*k=32*(2*k-1+1) by omega]
  exact family (by omega)
end Series
