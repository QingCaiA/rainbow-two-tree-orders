import Rainbow.FreeBridge
import Rainbow.SpineDegree

/-! Connecting two unrelated sets of admissible endpoints.
No density requirement on the cut between them. -/
noncomputable section
namespace Rainbow.Link
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T X Y U : Finset V} {B F : Finset C} {b A h l : ℕ}

noncomputable def reach (c : V → V → C) (S : Finset V) (F : Finset C) (X Y : Finset V) (l : ℕ) :=
  ∃ f : ℕ → V, Trail c S F f l ∧ f 0 ∈ X ∧ f l ∈ Y

noncomputable def space (h : ℕ) := 5*h*h + 4*h + 6
noncomputable def rate (h : ℕ) := freeRate h + space h + h

noncomputable def Ready (c : V → V → C) (S : Finset V) (B : Finset C) (X : Finset V) (b h : ℕ) :=
  X ⊆ S ∧ (space h*b < X.card ∨
    1 < (X.filter fun x => rate h*b < (nbr c S B x).card).card)

omit [DecidableEq V] [DecidableEq C] in
lemma reverse_reach (sc : ∀ u v, c u v = c v u) (p : reach c S F X Y l) :
    reach c S F Y X l := by
  obtain ⟨f,t,a,z⟩ := p
  let g := fun i => f (l-i)
  have eq (i : ℕ) (hi : i < l) : c (g i) (g (i+1)) =
      c (f (l-(i+1))) (f (l-(i+1)+1)) := by
    unfold g
    rw [sc,show l-(i+1)+1 = l-i by omega]
  refine ⟨g,⟨?_,?_,fun _ _ => t.sub _ (Nat.sub_le ..),?_⟩,by simpa [g],by simpa [g]⟩
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    have z' : l-i = l-j := t.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    omega
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    dsimp only at e
    rw [eq i hi,eq j hj] at e
    have z' : l-(i+1) = l-(j+1) := t.diff (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    omega
  intro i hi
  rw [eq i hi]
  exact t.ok _ (by omega)

lemma descend {f : ℕ → V} {m j : ℕ} (sub : Y ⊆ S)
    (p : Trail c S F f m) (sx : f 0 ∈ X)
    (here : f m ∈ deep c Y F h j) (room : m+j ≤ h) : reach c S F X Y (m+j) := by
  induction j generalizing f m with
  | zero => exact ⟨f,p,sx,here⟩
  | succ j ih =>
    change f m ∈ core c (deep c Y F h j) F (2*h) at here
    obtain ⟨z,hz,out,clear,fresh,_⟩ := step_out (m := m) (f := f) here (by omega) (c (f 0) (f 0))
    rw [show m+(j+1) = m+1+j by omega]
    apply ih (p.step (sub (deep_sub _ _ _ _ _ hz)) out clear fresh)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rwa [snoc_last]
    omega

/-- Some row uses the banned palette on at most b entries. -/
lemma clean_row (H : Caps c S B b A) (hf : F.card ≤ h) (sub : U ⊆ S)
    (many : 2*h*b < U.card) : ∃ u ∈ U, (nbr c S F u).card ≤ b := by
  by_contra! bad
  have e := (Book.below U b fun u hu => (bad u hu).le).trans
    ((Book.total_rows Subset.rfl sub F).trans (mass_bound c S F A fun i _ => H.all i))
  have j := Nat.mul_le_mul hf (Nat.mul_le_mul_left 2 H.sq)
  linarith only [e,j,Nat.mul_lt_mul_of_pos_right many H.pos]

lemma deep_room (H : Caps c S B b A) (hh : 3 ≤ h) (hf : F.card ≤ h)
    (sub : Y ⊆ S) (many : space h*b < Y.card) {j : ℕ} (le : j ≤ h) :
    2*b+2 < (deep c Y F h j).card := by
  have d := deep_loss (H.sub sub Subset.rfl) hh hf j
  unfold space at many
  linarith only [many,d,H.pos,Nat.mul_le_mul_right (5*h*b) le,Nat.zero_le (h*b)]

lemma wide (H : Caps c S B b A) (hh : 3 ≤ h) (hf : F.card ≤ h)
    (sx : X ⊆ S) (sy : Y ⊆ S) (x : space h*b < X.card)
    (y : space h*b < Y.card) (hl : 1 ≤ l) (le : l ≤ h) : reach c S F X Y l := by
  obtain ⟨u,hu,cheap⟩ := clean_row H hf sx
    ((Nat.mul_le_mul_right b (show 2*h ≤ space h by unfold space; omega)).trans_lt x)
  let T := deep c Y F h (l-1)
  have big : 2*b+2 < T.card := deep_room H hh hf sy y (by omega)
  have few := card_insert_le u (nbr c S F u)
  obtain ⟨v,hv,out⟩ := not_subset.mp
    (show ¬ T ⊆ insert u (nbr c S F u) from fun a => by have := card_le_card a; omega)
  obtain ⟨ne,no⟩ := not_or.mp (mt mem_insert.mpr out)
  have vs := sy (deep_sub _ _ _ _ _ hv)
  have p := (Trail.start c F (sx hu)).step vs (by simp [verts,ne])
    (fun e => no (mem_nbr.mpr ⟨vs,Ne.symm ne,e⟩)) (by simp [links])
  have t := descend sy p (X := X) (by simpa using hu)
    (j := l-1) (h := h) (by simpa using hv) (by omega)
  rwa [show 0+1+(l-1) = l by omega] at t

/-- A *single* specified high-degree root suffices opposite a large set.
The first small edge pays for the extra conflict on the second step. -/
lemma mixed (H : Caps c S B b A) (hh : 3 ≤ h) (hf : F.card ≤ h)
    {x : V} (xs : x ∈ S) (hx : x ∈ X) (dx : rate h*b < (nbr c S B x).card)
    (sy : Y ⊆ S) (y : space h*b < Y.card) (hl : 2 ≤ l) (le : l ≤ h) :
    reach c S F X Y l := by
  let D := nbr c S (B ∩ F) x
  let U := nbr c S B x \ D
  have small : D.card ≤ h*b :=
    (Book.row_palette fun i hi => degree_bound H.sym xs (H.small _ (mem_inter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans hf))
  have many : 2*h*b < U.card := by
    have z : (nbr c S B x).card ≤ U.card + D.card := card_le_card_sdiff_add_card
    have t := Nat.mul_le_mul_right b (show 3*h ≤ rate h by unfold rate space; omega)
    linarith
  obtain ⟨u,hu,cheap⟩ := clean_row H hf (show U ⊆ S from fun _ k =>
    (mem_nbr.mp (mem_sdiff.mp k).1).1) many
  obtain ⟨a,d⟩ := mem_sdiff.mp hu
  obtain ⟨us,xu,col⟩ := mem_nbr.mp a
  have ok : c x u ∉ F := fun e => d (mem_nbr.mpr ⟨us,xu,mem_inter.mpr ⟨col,e⟩⟩)
  let T := deep c Y F h (l-2)
  let Z := insert x (insert u (nbr c S F u ∪ nbr c S {c x u} u))
  have few : Z.card ≤ 2*b+2 := by
    have a' := (card_union_le _ _).trans (Nat.add_le_add cheap (degree_bound H.sym us (H.small _ col)))
    exact (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right a' 1)) 1 |>.trans
        (by omega))
  have big : 2*b+2 < T.card := deep_room H hh hf sy y (by omega)
  obtain ⟨v,hv,out⟩ := not_subset.mp (show ¬ T ⊆ Z from fun i =>
    not_le_of_gt big ((card_le_card i).trans few))
  simp only [Z,mem_insert,mem_union,not_or] at out
  have vs := sy (deep_sub _ _ _ _ _ hv)
  have uv := Ne.symm out.2.1
  obtain ⟨f,p,src,dst,_⟩ := seed xs us xu ok vs (Ne.symm out.1) uv
    (fun e => out.2.2.1 (mem_nbr.mpr ⟨vs,uv,e⟩))
    (fun e => out.2.2.2 (mem_nbr.mpr ⟨vs,uv,mem_singleton.mpr e⟩))
  have t := descend sy p (X := X) (by rwa [src]) (j := l-2) (h := h) (by rwa [dst]) (by omega)
  rwa [show 2+(l-2) = l by omega] at t

theorem connect (H : Caps c S B b A) (hh : 3 ≤ h) (hf : F.card ≤ h)
    (left : Ready c S B X b h) (right : Ready c S B Y b h)
    (hl : 3 ≤ l) (le : l ≤ h) : reach c S F X Y l := by
  obtain ⟨sx,p⟩ := left
  obtain ⟨sy,q⟩ := right
  rcases p with big|high
  · rcases q with many|more
    · exact wide H hh hf sx sy big many (by omega) le
    obtain ⟨v,hv,_⟩ := one_lt_card.mp more
    obtain ⟨vy,dv⟩ := mem_filter.mp hv
    exact reverse_reach H.sym (mixed H hh hf (sy vy) vy dv sx big (by omega) le)
  obtain ⟨u,hu,_⟩ := one_lt_card.mp high
  obtain ⟨ux,du⟩ := mem_filter.mp hu
  rcases q with many|more
  · exact mixed H hh hf (sx ux) ux du sy many (by omega) le
  obtain ⟨v,hv,out⟩ := not_subset.mp (show ¬ _ ⊆ ({u} : Finset V) from
    fun a => not_le_of_gt more ((card_le_card a).trans (card_singleton _).le))
  obtain ⟨vy,dv⟩ := mem_filter.mp hv
  have small := Nat.mul_le_mul_right b (show freeRate h ≤ rate h by unfold rate; omega)
  obtain ⟨f,t,src,dst⟩ := free_bridge H hh (sx ux) (sy vy) (Ne.symm (mt mem_singleton.mpr out))
    (small.trans_lt du) (small.trans_lt dv) l hl le F hf
  exact ⟨f,t,by rwa [src],by rwa [dst]⟩

end Rainbow.Link
