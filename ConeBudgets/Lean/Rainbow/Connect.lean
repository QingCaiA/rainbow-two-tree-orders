import Rainbow.Return
import Rainbow.ListBound

/-!
# Rainbow paths with both endpoints prescribed

A small-colour neighbour of the terminal vertex is useful if it can
always complete a path in two steps. The exceptions have short lists
which cover both ends of almost every pair. Peeling the useful vertices
then gives room for a path of the desired length.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B : Finset C} {b A h : ℕ} {v w : V}

noncomputable def bridgeRate (h : ℕ) : ℕ := 5*h*h + 6*h + 12

/-- Robust two-step completion through a specified set of intermediate vertices. -/
def FinishAt (c : V → V → C) (T : Finset V) (w : V) (h : ℕ) (y : V) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ T, x ∉ U ∧ c y x ∉ F ∧ c w x ∉ F ∧ c y x ≠ c w x

private lemma bridge_list (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))

private lemma bridge_bad (H : Caps c S B b A) (hw : w ∈ S)
    (sub : Y ⊆ nbr c S B w)
    (bad : ∀ y ∈ Y, ¬ FinishAt c (nbr c S B w) w h y) :
    Y.card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
  have block (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ nbr c S B w, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases hy : y ∈ Y
    · have nope := bad y hy
      unfold FinishAt at nope
      push_neg at nope
      obtain ⟨U,F,hu,hf,fail⟩ := nope
      refine ⟨U,F,hu,hf,fun _ x hx out free ne => ?_⟩
      by_contra unused
      exact ne (fail x hx out unused free)
    · exact ⟨∅,∅,by simp,by simp,fun e => (hy e).elim⟩
  choose U F hit using block
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ nbr c S {c w y} y
  have incl : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  refine sparse_lists H incl F E (fun y _ => (hit y).2.1) ?_ ?_
  · intro y hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit y).1 (bridge_list H hw _ (hit y).2.1)))
      (degree_bound H.sym (incl hy) (H.small _ (mem_nbr.mp (sub hy)).2.2)))
  · intro y hy z hz ne yz zy
    obtain ⟨zs,wz,col⟩ := mem_nbr.mp (sub hz)
    apply (hit y).2.2 hy z (sub hz)
    · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
    · exact fun e => yz (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨col,e⟩⟩)))
    · exact fun e => zy (mem_union_right _ (mem_nbr.mpr
        ⟨incl hy,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩))

/-- A large deep layer of vertices supporting robust two-step completion. -/
lemma bridge_room (H : Caps c S B b A) (hh : 3 ≤ h) (hw : w ∈ S)
    (dw : bridgeRate h*b < (nbr c S B w).card) (j : ℕ) (jh : j ≤ h) :
    ∃ T ⊆ nbr c S B w, (∀ y ∈ T, FinishAt c (nbr c S B w) w h y) ∧
      4*b+4 < (deep c T ∅ h j).card := by
  classical
  let N := nbr c S B w
  let T := N.filter (FinishAt c N w h)
  have sub : T ⊆ N := filter_subset _ _
  have few : (N \ T).card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
    refine bridge_bad H hw sdiff_subset ?_
    intro y hy e
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩)
  have count := card_sdiff_add_card_eq_card sub
  have ts : T ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  have loss := deep_loss (H.sub ts Subset.rfl) hh (F := ∅) (by simp) j
  refine ⟨T, sub, fun _ hy => (mem_filter.mp hy).2, ?_⟩
  change bridgeRate h*b < N.card at dw
  unfold bridgeRate at dw
  linarith only [count,loss,few,dw,H.pos,Nat.mul_le_mul_left h H.pos,
    Nat.mul_le_mul_right (5*h*b) jh]

/-- Avoid sparse exceptions on each side of a Cartesian product. -/
private lemma bridge_pair (R D : V → Finset V)
    (r : ∀ u ∈ U, (R u).card ≤ 2*b+2) (d : ∀ y ∈ Y, (D y).card ≤ b+1)
    (nu : 4*b+4 < U.card) (ny : 4*b+4 < Y.card) :
    ∃ u ∈ U, ∃ y ∈ Y, y ∉ R u ∧ u ∉ D y := by
  let L := U.biUnion fun u => (R u).image (Prod.mk u)
  let M := Y.biUnion fun y => (D y).image (fun u => (u,y))
  have rl : L.card ≤ U.card*(2*b+2) :=
    card_biUnion_le_card_mul _ _ _ fun u hu => card_image_le.trans (r u hu)
  have dm : M.card ≤ Y.card*(b+1) :=
    card_biUnion_le_card_mul _ _ _ fun y hy => card_image_le.trans (d y hy)
  have small : (L ∪ M).card < (U ×ˢ Y).card := by
    rw [card_product]
    apply lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add rl dm))
    have n : 2*(b+1) < U.card := by omega
    linarith only [Nat.mul_lt_mul_of_pos_left ny (show 0 < U.card by omega),
      Nat.mul_lt_mul_of_pos_left n (show 0 < Y.card by omega)]
  obtain ⟨⟨u,y⟩,inset,out⟩ := not_subset.mp (fun sub => (not_le_of_gt small) (card_le_card sub))
  obtain ⟨hu,hy⟩ := mem_product.mp inset
  exact ⟨u,hu,y,hy,fun e => out (mem_union_left _
    (mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ e⟩)), fun e => out (mem_union_right _
    (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ e⟩))⟩

/-- Find a rainbow path v,u,y,w while allowing the penultimate vertex
to be restricted to a large subset of the terminal neighbourhood. -/
private lemma bridge_seed (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S)
    (ne : v ≠ w) (sub : Y ⊆ nbr c S B w)
    (nu : 4*b+4 < (nbr c S B v).card) (ny : 4*b+4 < Y.card) :
    ∃ f, Trail c S ∅ f 2 ∧ f 0 = v ∧ f 2 ∈ Y ∧ w ∉ verts f 2 ∧
      c (f 2) w ∉ links c f 2 := by
  let R := fun u => insert v (insert u (nbr c S {c v u} u ∪ nbr c S {c v u} w))
  let D := fun y => insert w (nbr c S {c w y} y)
  have r : ∀ u ∈ nbr c S B v, (R u).card ≤ 2*b+2 := by
    intro u hu
    obtain ⟨us,_,col⟩ := mem_nbr.mp hu
    have cap := H.small _ col
    have z := (card_union_le _ _).trans
      (Nat.add_le_add (degree_bound H.sym us cap) (degree_bound H.sym hw cap))
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    omega
  have d : ∀ y ∈ Y, (D y).card ≤ b+1 := by
    intro y hy
    obtain ⟨ys,_,col⟩ := mem_nbr.mp (sub hy)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (degree_bound H.sym ys
      (H.small _ col)) 1)
  obtain ⟨u,hu,y,hy,left,right⟩ := bridge_pair R D r d nu ny
  obtain ⟨us,vu,_⟩ := mem_nbr.mp hu
  obtain ⟨ys,wy,_⟩ := mem_nbr.mp (sub hy)
  simp only [R,D,mem_insert,mem_union,mem_nbr,mem_singleton,not_or] at left right
  have uy : u ≠ y := Ne.symm left.2.1
  have a : c u y ≠ c v u := fun e => left.2.2.1 ⟨ys,uy,e⟩
  have e : c w y ≠ c v u := fun q => left.2.2.2 ⟨ys,wy,q⟩
  have g : c w y ≠ c u y := fun q =>
    right.2 ⟨us,uy.symm,(H.sym y u).trans q.symm⟩
  obtain ⟨f,p,f0,f2,links2,verts2⟩ := seed hv us vu (F := ∅) (by simp)
    ys (Ne.symm left.1) uy (by simp) a
  refine ⟨f,p,f0,by rwa [f2],?_,?_⟩
  · rw [verts2]
    simp [wy,Ne.symm right.1,ne.symm]
  · rw [f2,H.sym y w,links2]
    simp [e,g]

private lemma bridge_walk (H : Caps c S B b A) (hw : w ∈ S)
    (sub : T ⊆ nbr c S B w) (good : ∀ y ∈ T, FinishAt c (nbr c S B w) w h y)
    {f : ℕ → V} {m j : ℕ} (p : Trail c S ∅ f m) (src : f 0 = v)
    (free : w ∉ verts f m) (pos : f m ∈ deep c T ∅ h j) (size : m+j+2 ≤ h) :
    ∃ g, Trail c S ∅ g (m+j+2) ∧ g 0 = v ∧ g (m+j+2) = w := by
  induction j generalizing f m with
  | zero =>
    obtain ⟨x,hx,out,ex,ew,ne⟩ := good _ pos (verts f m) (links c f m)
      ((verts_le f m).trans (by omega)) ((links_le c f m).trans (by omega))
    obtain ⟨xs,wx,_⟩ := mem_nbr.mp hx
    have path := p.step xs out (by simp) ex
    have no : w ∉ verts (snoc f m x) (m+1) := by rw [verts_snoc]; simp [wx,free]
    have fresh : c (snoc f m x (m+1)) w ∉ links c (snoc f m x) (m+1) := by
      rw [snoc_last,H.sym x w,links_snoc]
      simp [ew,ne.symm]
    refine ⟨_,path.step hw no (by simp) fresh,?_,snoc_last ..⟩
    rwa [snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _)]
  | succ j ih =>
    change f m ∈ core c (deep c T ∅ h j) ∅ (2*h) at pos
    obtain ⟨x,hx,out,ok,unused,_⟩ := step_out (f := f) (m := m) pos (by omega) (c v w)
    obtain ⟨xs,wx,_⟩ := mem_nbr.mp (sub (deep_sub _ _ _ _ _ hx))
    rw [show m+(j+1)+2 = m+1+j+2 by omega]
    apply ih (p.step xs out ok unused)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rw [verts_snoc]; simp [wx,free]
    · rwa [snoc_last]
    · omega

/-- Prescribe both endpoints of a rainbow simple path of any length
from three to h. Only small-colour degrees at the two endpoints matter. -/
theorem long_bridge (H : Caps c S B b A) (hh : 3 ≤ h) (hv : v ∈ S)
    (hw : w ∈ S) (ne : v ≠ w)
    (dv : bridgeRate h*b < (nbr c S B v).card)
    (dw : bridgeRate h*b < (nbr c S B w).card) (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h) :
    ∃ f : ℕ → V, Trail c S ∅ f l ∧ f 0 = v ∧ f l = w := by
  obtain ⟨T,sub,good,big⟩ := bridge_room H hh hw dw (l-4) (by omega)
  have nv : 4*b+4 < (nbr c S B v).card := by
    have lower : 12*b ≤ bridgeRate h*b :=
      Nat.mul_le_mul_right _ (by unfold bridgeRate; omega)
    have := H.pos
    omega
  obtain ⟨f,p,src,loc,free,last⟩ := bridge_seed H hv hw ne
    ((deep_sub _ _ _ _ _).trans sub) nv big
  rcases hl.eq_or_lt with rfl | long
  · refine ⟨_,p.step hw free (by simp) last,?_,snoc_last ..⟩
    rwa [snoc_old _ _ (Nat.zero_le _)]
  · have path := bridge_walk H hw sub good p src free loc (by omega)
    rwa [show 2+(l-4)+2 = l by omega] at path

end Rainbow
