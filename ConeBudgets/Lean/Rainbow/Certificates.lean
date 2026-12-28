import Rainbow.RootGrid
import Rainbow.Transfer

/-! From the unrooted rectangle theorem to a bound on the mass remaining
after removing every admissible root. -/
noncomputable section
namespace Rainbow.Link
open Finset Filter Routes
open scoped Classical

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S : Finset V} {B : Finset C} {b M q p t : ℕ}

noncomputable def bill (q p t : ℕ) := factor q + 4*p + price q p t + (price q p t)^3

theorem rectangle (H : Caps c S B b M) (cap : S.card ≤ M)
    (size : M*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : bill q p t ≤ b) (excess : bill q p t*b^2 < mass c S B) :
    Block (Pair c S q) S p t := by
  obtain ⟨P⟩ := local_lists c S q
  unfold bill at big
  have ph : (price q p t)^3 ≤ b^2 :=
    (show (price q p t)^3 ≤ b by omega).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨I,si,hi,J,sj,hj,dis,e⟩ := force_block (D := fun _ _ => False) (p := p) (t := t)
    H P (fun _ u => pair_ne u rfl) cap size room (by omega) (by omega)
    (cube_fit ph room)
    ((Nat.mul_le_mul_right _ (show factor q ≤ bill q p t by unfold bill; omega)).trans_lt excess)
    (by simp [volume,Book.count,Book.sel])
  exact ⟨I,si,hi,J,sj,hj,dis,fun u a v k => (e u a v k).1⟩

variable {A D E A' D' E' : Type*}
  [Fintype A] [Fintype D] [Fintype E] [Fintype A'] [Fintype D'] [Fintype E']

noncomputable abbrev base (D E : Type*) (a : A) : (A ⊕ D) ⊕ E := .inl (.inl a)

/-- Either part may be named first when presenting a bipartite multigraph. -/
theorem certified_sub (l : E → A) (r : E → D) (a : A) :
    Certified (Routes.Sub l r) (base D E a) := by
  intro h
  let q := cost A D E + 2*h
  let p := Fintype.card A + h
  let t := Fintype.card D + h
  refine ⟨bill q p t,?_⟩
  intro n k b M c S B H cap size room big
  let T := S \ roots c S (Routes.Sub l r) (base D E a) h
  have sub : T ⊆ S := sdiff_subset
  have sz := card_le_card sub
  by_contra! excess
  obtain ⟨I,si,hi,J,sj,hj,dis,e⟩ := rectangle (H.sub sub Subset.rfl)
    (sz.trans cap) ((Nat.mul_le_mul_left _ sz).trans size)
    ((Nat.pow_le_pow_left sz 3).trans room) big excess
  have pos : 0 < I.card := by
    rw [hi]
    have := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
    unfold p
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  apply (mem_sdiff.mp (si hx)).2
  refine Book.mem_sel.mpr ⟨sub (si hx),rooted_grid H.sym (si.trans sub) (sj.trans sub)
    dis hi.ge hj.ge ?_ l r a hx⟩
  intro u hu v hv F hf
  obtain ⟨z,zs,w⟩ := pair_flip (e u hu v hv) F hf
  exact ⟨z,sub zs,w⟩

omit [Fintype C] in
/-- Distance two has a separate sufficient condition. The two placements
may use opposite orientations of the same rich rectangle. -/
theorem across_pair {h : ℕ} (H : Caps c S B b M)
    {I J : Finset V} (si : I ⊆ S) (sj : J ⊆ S) (dis : Disjoint I J)
    (l : E → A) (r : E → D) (a : A) (l' : E' → A') (r' : E' → D') (a' : A')
    (hl : Fintype.card A + h ≤ I.card) (hr : Fintype.card D + h ≤ J.card)
    (hl' : Fintype.card A' + h ≤ J.card) (hr' : Fintype.card D' + h ≤ I.card)
    (q1 : cost A D E + 2*h ≤ q) (q2 : cost A' D' E' + 2*h ≤ q)
    (grid : ∀ u ∈ I, ∀ v ∈ J, Pair c S q v u)
    {F : Finset C} {s : ℕ} (few : F.card ≤ s)
    (large : budget ((A ⊕ D) ⊕ E) 1 s ≤ h) :
    Protected c S F (Join (Routes.Sub l r) (base D E a) (Routes.Sub l' r') (base D' E' a') 1) := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
  have pos' := Fintype.card_pos_iff.mpr (show Nonempty A' from ⟨a'⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < J.card by omega)
  have p := pair_flip (grid x hx y hy)
  have sq : s ≤ q := by unfold budget at large; omega
  obtain ⟨z,sz,xz,yz,d,fx,fy⟩ := p F (few.trans sq)
  obtain ⟨f,t,src,dst,_⟩ := seed (si hx) sz xz fx (sj hy) (pair_ne p) yz.symm
    (by rwa [H.sym z y]) (by rw [H.sym z y]; exact d.symm)
  apply assemble H.sym t few
  · rw [src]
    intro U K hu hk
    exact rooted_grid H.sym si sj dis hl hr
      (fun u i v j Z hz => pair_flip (grid u i v j) Z (hz.trans q1))
      l r a hx U K (hu.trans large) (hk.trans large)
  rw [dst]
  intro U K hu hk
  exact rooted_grid H.sym sj si dis.symm hl' hr'
    (fun v j u i Z hz => grid u i v j Z (hz.trans q2))
    l' r' a' hy U K (hu.trans large) (hk.trans large)

end Rainbow.Link
