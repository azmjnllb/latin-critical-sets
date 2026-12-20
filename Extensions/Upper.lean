import Intersect
namespace Count
open Third Classical
set_option autoImplicit false
abbrev R : Axis := Prod.fst
abbrev J : Axis := fun t => t.2.1
abbrev Z : Axis := fun t => t.2.2
theorem lines {n : Nat} {S : T → Prop} (h : Square n S) : Lines n S R J Z := by
  constructor
  · constructor
    · intro a b ha hb
      obtain ⟨z,hz,_⟩ := h.cells a b ha hb
      exact ⟨_,hz,rfl,rfl⟩
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ u v rfl' eq
      change x=a at rfl'
      change y=b at eq
      subst a b
      obtain ⟨p,q,_⟩ := h.bounds x y z u
      obtain ⟨_,_,f⟩ := h.cells x y p q
      rw [(f _ u).trans (f _ v).symm]
  · constructor
    · intro a b ha hb
      obtain ⟨z,hz,_⟩ := h.rows a b ha hb
      exact ⟨_,hz,rfl,rfl⟩
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ u v e eq
      change x=a at e
      change z=c at eq
      subst a c
      obtain ⟨p,_,q⟩ := h.bounds x y z u
      obtain ⟨_,_,f⟩ := h.rows x z p q
      rw [(f _ u).trans (f _ v).symm]
  · constructor
    · intro a b ha hb
      obtain ⟨z,hz,_⟩ := h.cols a b ha hb
      exact ⟨_,hz,rfl,rfl⟩
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ u v e eq
      change y=b at e
      change z=c at eq
      subst b c
      obtain ⟨_,p,q⟩ := h.bounds x y z u
      obtain ⟨_,_,f⟩ := h.cols y z p q
      rw [(f _ u).trans (f _ v).symm]
  · exact fun t ht => h.bounds _ _ _ ht

theorem card {n : Nat} {P : List T} (lat : Latin n P) : P.length = n*n := by
  have len (L : List T) : (graph L).length = L.length*3 := by
    induction L with
    | nil => simp [graph]
    | cons a l ih => unfold graph at *; simp [ih,edges,Nat.add_mul,Nat.add_comm]; omega
  have dim (L : List Nat) : (L.flatMap (fun i => (List.range n).flatMap fun x =>
      (List.range n).map fun y => (i,x,y))).length = L.length*(n*n) := by
    rw [List.length_flatMap]
    simp only [List.length_flatMap,List.length_map]
    have k : ((List.range n).map (fun _ => (List.range n).length)).sum = n*n := by
      simpa [mass] using const (List.range n) (List.range n).length
    simp only [k]
    exact const _ _
  have h := lat.length_eq
  unfold target at h
  rw [len,dim,List.length_range] at h
  omega

theorem incidence {n : Nat} {P : List T} (h : Critical n P) :
    ∃ H S, Board n H S R J Z ∧ P.length+H.length=n*n := by
  obtain ⟨H,lat,_⟩ := h.1
  obtain ⟨_,S,hs,_,only,alt⟩ := ordinary h
  have eq := only _ (toSquare lat) (fun t ht => List.mem_append_left _ ht)
  subst S
  refine ⟨H,_,⟨lines hs,?_,?_,?_,?_⟩,by simpa using card lat⟩
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩; simp [R,J,Z]; grind
  · exact (List.nodup_append.mp (separateGraph (latinND lat)).1).2.1
  · exact fun t ht => List.mem_append_right _ ht
  · intro t ht no
    obtain ⟨U,u,he,nu⟩ := alt t ((List.mem_append.mp ht).resolve_right no)
    refine ⟨U,lines u,nu,?_⟩
    intro x hx nx ne
    exact (List.mem_append.mp hx).resolve_left (fun hm => nx (he _ ((List.mem_erase_of_ne ne).mpr hm)))

theorem upper {n : Nat} {P : List T} (hn : 64 ≤ n) (h : Critical n P) :
    (4*n - (n*n - P.length))^2 < 324*n := by
  obtain ⟨H,S,l,sz⟩ := incidence h
  apply Classical.byContradiction
  intro bad
  let d := 4*n - (n*n-P.length)
  let p := (d+8)/9
  have big : 324*n ≤ d*d := by rw [← Nat.pow_two]; exact Nat.le_of_not_lt bad
  have hd : 144 ≤ d := by
    by_cases hh : d ≤ 143
    · have := Nat.mul_le_mul hh hh; omega
    omega
  have hp : 16 ≤ p := by unfold p; omega
  have few : H.length + 9*p ≤ 4*n+8 := by unfold p d; unfold d at hd; omega
  have cap : 4*n ≤ p*p := by
    have e : d ≤ 9*p := by unfold p; omega
    have k := Nat.mul_le_mul e e
    rw [Nat.mul_assoc,Nat.mul_left_comm p] at k
    omega
  have hp' : p-2+2 = p := by omega
  obtain ⟨a,_,da⟩ := heavy (p := p-2) l.rot hn (by omega) (by rwa [hp']) (by rwa [hp'])
  obtain ⟨b,_,db⟩ := heavy (p := p-2) l.rot.rot hn (by omega) (by rwa [hp']) (by rwa [hp'])
  obtain ⟨c,_,dc⟩ := heavy (p := p-2) l hn (by omega) (by rwa [hp']) (by rwa [hp'])
  let W := sel H (fun t => R t≠a ∧ J t≠b ∧ Z t≠c)
  have q : Rest n p H W S R J Z a b c := ⟨l,rfl,da,db,dc⟩
  by_cases e : excess n W R ≤ excess n W Z
  · by_cases f : excess n W J ≤ excess n W Z
    · exact impossible q hp cap few f e
    · exact impossible q.rot.rot hp cap few (by omega) (by omega)
  · by_cases f : excess n W J ≤ excess n W R
    · exact impossible q.rot hp cap few (by omega) f
    · exact impossible q.rot.rot hp cap few (by omega) (by omega)
#print axioms upper
end Count
