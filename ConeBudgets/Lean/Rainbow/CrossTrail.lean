import Rainbow.OrdersOfJoins

/-! A clean first edge and a reservoir of two-edge paths. -/
noncomputable section
namespace Rainbow.Damage
open Finset Routes Link
open scoped Classical
variable {V C W : Type*} {c : V → V → C} {I J S X : Finset V} {F : Finset C}
    {m q p : ℕ} {x y : V}

variable [DecidableEq V] [DecidableEq C]

/-- One direct step is enough even for a long odd path. All further
steps come in pairs. The intermediate vertices need not lie in X. -/
theorem walk_from_pool (sym : ∀ u v, c u v = c v u)
    (inc : X ⊆ S) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) (ok : c x y ∉ F)
    (pool : ∀ u ∈ X, ∀ U : Finset V, U.card ≤ m →
      ∃ v ∈ X, v ∉ U ∧ Pair c S q u v)
    (price : F.card + 2*m ≤ q) :
    reach c S F X X m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => exact ⟨_,Trail.start c F (inc hx),hx,hx⟩
    | 1 =>
      have t := (Trail.start c F (inc hx)).step (inc hy) (by simp [verts,ne.symm])
        ok (by simp [links])
      exact ⟨_,t,by simpa,by simpa⟩
    | m+2 =>
      obtain ⟨f,t,st,en⟩ := ih m (by omega)
        (fun u hu U hU => pool u hu U (by omega)) (by omega)
      let U := verts f m
      have us : U.card ≤ m+1 := verts_le ..
      obtain ⟨v,hv,out,h⟩ := pool (f m) en U (by omega)
      let K := F ∪ links c f m ∪ U.image (c (f m))
      have ks : K.card ≤ q := (card_union_le _ _).trans
        ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (links_le ..) _))
          (card_image_le.trans us)).trans (by omega))
      obtain ⟨z,hz,_,vz,d,a,b⟩ := h K ks
      have nf : z ∉ verts f m := fun e => a (mem_union_right _ (mem_image_of_mem _ e))
      simp only [K,mem_union,not_or] at a b
      have t' := t.step hz nf a.1.1 a.1.2
      have last := t'.step (inc hv) (by rw [verts_snoc]; exact mt mem_insert.mp (not_or.mpr ⟨vz,out⟩)) (by rw [snoc_last,sym z v]; exact b.1.1)
        (by rw [snoc_last,sym z v,links_snoc,mem_insert]; exact not_or.mpr ⟨d.symm,b.1.2⟩)
      exact ⟨_,last,by simpa using st,by simpa using hv⟩

/-- An interface independent of the representation of the target. -/
def FromGrid (G : W → W → Prop) (p q : ℕ) : Prop :=
  ∀ {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C} {S : Finset V}
    {e : C}, (∀ x y, c x y = c y x) →
    Block (fun x y => Pair c S q x y ∧ c x y ≠ e) S p p → Protected c S {e} G

variable {A D E A' D' E' : Type*}
  [Fintype A] [Fintype D] [Fintype E] [Fintype A'] [Fintype D'] [Fintype E']

omit [DecidableEq C] in
private theorem either_root {j : ℕ} (sym : ∀ u v, c u v = c v u)
    (si : I ⊆ S) (sj : J ⊆ S) (dis : Disjoint I J)
    (hi : I.card = p) (hj : J.card = p)
    (grid : ∀ u ∈ I, ∀ v ∈ J, Pair c S q v u)
    (l : E → A) (r : E → D) (a : A)
    (wide : Fintype.card A + Fintype.card D + j ≤ p)
    (many : cost A D E + 2*j ≤ q) (h : x ∈ I ∪ J) :
    Supply c S (Routes.Sub l r) (base D E a) j x := by
  rcases mem_union.mp h with t|t
  · exact rooted_grid sym si sj dis (by omega) (by omega)
      (fun u hu v hv K k => pair_flip (grid u hu v hv) K (k.trans many)) l r a t
  exact rooted_grid sym sj si dis.symm (by omega) (by omega)
    (fun v hv u hu K k => grid u hu v hv K (k.trans many)) l r a t

theorem spliced_grid (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ) :
    ∃ p q, FromGrid (Splice l r a l' r' a' m) p q := by
  let j := Link.budget ((A ⊕ D) ⊕ E) m 1
  let p := Fintype.card A + Fintype.card D + Fintype.card A' + Fintype.card D' + j + m + 2
  let q := cost A D E + cost A' D' E' + 2*j + 2*(m+1) + 1
  refine ⟨p,q,?_⟩
  intro V C dv dc c S e sym grid
  obtain ⟨I,si,hi,J,sj,hj,dis,h⟩ := grid
  have large : m+1 < p := by unfold p; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < J.card by omega)
  have pool : ∀ u ∈ I ∪ J, ∀ U : Finset V, U.card ≤ m+1 →
      ∃ v ∈ I ∪ J, v ∉ U ∧ Pair c S q u v := by
    intro u hu U us
    rcases mem_union.mp hu with t|t
    · obtain ⟨v,hv,out⟩ := not_subset.mp (show ¬ J ⊆ U from
        fun sub => by have := card_le_card sub; omega)
      exact ⟨v,mem_union_right _ hv,out,pair_flip (h u t v hv).1⟩
    obtain ⟨v,hv,out⟩ := not_subset.mp (show ¬ I ⊆ U from
      fun sub => by have := card_le_card sub; omega)
    exact ⟨v,mem_union_left _ hv,out,(h v hv u t).1⟩
  obtain ⟨f,t,st,en⟩ := walk_from_pool (F := {e}) sym (union_subset si sj)
    (mem_union_right _ hy) (mem_union_left _ hx) (pair_ne (h x hx y hy).1)
    (mt mem_singleton.mp (h x hx y hy).2) pool (by rw [card_singleton]; unfold q; omega)
  have good := fun u hu v hv => (h u hu v hv).1
  exact assemble sym t (card_singleton e).le
    (either_root (j := j) sym si sj dis hi hj good l r a
      (by unfold p; omega) (by unfold q; omega) st)
    (either_root (j := j) sym si sj dis hi hj good l' r' a'
      (by unfold p; omega) (by unfold q; omega) en)

end Rainbow.Damage
