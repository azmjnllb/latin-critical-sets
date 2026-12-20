import Lift
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Third
theorem peel {kind : Nat → T} (hd : ∀ i, kind i ∈ oddTypes) (n : Nat)
    (sol : List T) (bs : List Block)
    (eq : (graph (holes kind n)).Perm (graph sol ++ bs.flatMap Block.paid))
    (valid : ∀ b ∈ bs, Valid b)
    (tips : ∀ e ∈ bs.flatMap Block.paid, both tip e) :
    sol.Perm (holes kind n) ∧ ∀ b ∈ bs, b.sol.Perm (G b.kind) ∧ b.paid = [] := by
  induction n generalizing sol bs with
  | zero =>
    apply assembled sol bs eq _ _ valid
    · intro e he
      have h : e ∈ graph K := eq.mem_iff.mpr (List.mem_append_right _ he)
      exact tipsK e h (tips e he).1 (tips e he).2
    · intro t ht
      apply hitK
      apply pool_full
      intro e he
      exact eq.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,he⟩))
  | succ n ih =>
    let k := base n
    have hk : 32 ≤ k := by unfold k base; omega
    let hi := sol.filter (high k)
    let lo := sol.filter (fun t => !high k t)
    let rest := bs.flatMap Block.paid
    have splitSol : (hi ++ lo).Perm sol := List.filter_append_perm _ _
    have h : (graph (piece k (kind n)) ++ graph (holes kind n)).Perm
        (graph hi ++ (graph lo ++ rest)) := by
      rw [holes,graph,List.flatMap_append] at eq
      have splitG := splitSol.symm.flatMap_right edges
      rw [List.flatMap_append] at splitG
      rw [← List.append_assoc]
      exact eq.trans (splitG.append_right _)
    have hc := coldEdges (k := k) (ts := lo)
      (fun t ht => by simpa using (List.mem_filter.mp ht).2)
    obtain ⟨highEq,lowEq⟩ := filterStep (k := k) h
      (fun _ he => (pieceShape hk (hd n) he).2.1)
      (fun e he => by
        have hh := boundH hd n e he
        simp [hot,k]; omega)
      (fun e he => by
        rcases List.mem_append.mp he with h1|h2
        · exact hc e h1
        · have hh := tips e h2
          simp only [both,tip] at hh
          simp [hot]; omega)
    let cost := (graph hi).filter (fun e => !hot k e)
    let b : Block := ⟨kind n,hi.map (mapT (down k)),cost⟩
    obtain ⟨vb,tb,pb⟩ := detach hk (hd n)
      (fun t ht => (List.mem_filter.mp ht).2) highEq
    have eq' : (graph (holes kind n)).Perm (graph lo ++ (b::bs).flatMap Block.paid) := by
      change (graph (holes kind n)).Perm (graph lo ++ (cost ++ rest))
      rw [← List.append_assoc]
      exact lowEq.trans (by rw [← List.append_assoc]; exact List.perm_append_comm.append_right _)
    obtain ⟨plo,prest⟩ := ih lo (b::bs) eq'
      (fun u hu => by rcases List.mem_cons.mp hu with rfl|h'; exact vb; exact valid _ h')
      (fun e he => by
        change e ∈ cost ++ rest at he
        exact (List.mem_append.mp he).elim (tb e) (tips e))
    have phi := pb (prest b (by simp)).1
    exact ⟨splitSol.symm.trans (phi.append plo),fun u hu => prest u (by simp [hu])⟩

theorem unique {kind : Nat → T} (hd : ∀ i, kind i ∈ oddTypes) (n : Nat)
    (sol : List T) (eq : (graph (holes kind n)).Perm (graph sol)) :
    sol.Perm (holes kind n) :=
  (peel hd n sol [] (by simpa using eq) (by simp) (by simp)).1

def pattern (i : Nat) : T := oddTypes[i%4]?.getD (0,0,1)
theorem pattern_ok (i : Nat) : pattern i ∈ oddTypes := by
  have h : ∀ j : Fin 4, (oddTypes[j.val]?.getD (0,0,1)) ∈ oddTypes := by native_decide
  exact h ⟨i%4,by omega⟩

theorem unique9216 (sol : List T)
    (eq : (graph (holes pattern 4592)).Perm (graph sol)) :
    sol.Perm (holes pattern 4592) := unique pattern_ok 4592 sol eq
#print axioms unique9216
end Third

