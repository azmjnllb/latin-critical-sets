import Assembly
import Sparse
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Series
open Third
def data := ((include_str "centers.txt").splitOn "\n").map (fun s => s.trimAscii.toString) |>.toArray
def mat (q : Nat) : List T :=
  let i := if q=32 then 0 else if q=27 then 1 else q-52
  ((data[i]?.getD "").splitOn " ").zipIdx.map fun v => (v.2/q,v.2%q,v.1.toNat?.getD 999)
def centerOK (q : Nat) := cert q (mat q) && K.all (mat q).contains
theorem baseOK : centerOK 32 = true := by native_decide
theorem extendedOK : ∀ i : Fin 64, centerOK (54+i.val) = true := by native_decide
theorem littleOK : centerOK 27 = true := by native_decide
theorem centerSpec {q : Nat} (h : centerOK q = true) : Latin q (mat q) ∧ K ⊆ mat q := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨cert_ok a,fun {_} ht => List.contains_iff_mem.mp (List.all_eq_true.mp b _ ht)⟩
end Series

