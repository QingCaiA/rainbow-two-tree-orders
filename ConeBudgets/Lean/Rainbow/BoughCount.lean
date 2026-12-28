import Rainbow.ScarStock
/- R51 two-view argument with one exception paid in local degree. -/
namespace Rainbow.Bough
open Canopy Finset Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S U T Y : Finset V} {c : V → V → C} {B : Finset C} {x z : V}
  {b A M q m d s n : ℕ} {o : C}

private lemma local_bound (H : Caps c S B b M) (sub : Y ⊆ S) (hs : A ≤ s*s)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A) (lim : Scar.Limited c S o s)
    (D : V → Finset C) (short : ∀ y ∈ Y, (D y).card ≤ q)
    (g : V → V → Prop) (few : ∀ y ∈ Y, count Y (g y) ≤ m)
    (hit : ∀ y ∈ Y, ∀ u ∈ Y, ¬ g y u → ¬ g u y → y ≠ u ∧ c y u ∈ D y) :
    Y.card ≤ 3*q*s + 2*m + s := by
  let f (y u : V) := y ≠ u ∧ c y u ∈ (univ : Finset C) ∧ c y u ∈ D y ∧ c y u ∈ D u
  have step (y : V) (hy : y ∈ Y) :
      Y.card ≤ count Y (f y) + (count Y (g y) + count Y (fun u => g u y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro u hu
    by_cases a : g y u
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hu,a⟩))
    by_cases b' : g u y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hu,b'⟩))
    obtain ⟨ne,h⟩ := hit y hy u hu a b'
    exact mem_union_left _ (mem_sel.mpr ⟨hu,ne,mem_univ _,h,
      (H.sym y u).symm ▸ (hit u hu y hy b' a).2⟩)
  have ff : (∑ y ∈ Y, count Y (f y)) ≤ 3*Y.card*q*s + Y.card*s := by
    let I : Finset C := univ.erase o
    apply le_trans _ (Nat.add_le_add
      (both (B:=I) sub D (fun i hi => norm i (mem_erase.mp hi).1) short hs)
      (times Y s (f:=fun y => (nbr c S {o} y).card) (fun y hy => lim y (sub hy))))
    rw [←sum_add_distrib]
    refine sum_le_sum fun y _ => le_trans (card_le_card ?_) (card_union_le ..)
    intro u hu
    obtain ⟨uy,ne,_,a,h⟩ := mem_sel.mp hu
    by_cases e : c y u = o
    · exact mem_union_right _ (mem_nbr.mpr ⟨sub uy,ne,mem_singleton.mpr e⟩)
    exact mem_union_left _ (mem_sel.mpr ⟨uy,ne,mem_erase.mpr ⟨e,mem_univ _⟩,a,h⟩)
  have all := below Y _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count Y Y g] at all
  rcases Y.eq_empty_or_nonempty with rfl|ne
  · simp
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [all,ff,times Y _ few]

private lemma fibres {I : Type*} [Fintype I] (r : V → I)
    (h : ∀ T ⊆ Y, (∀ y ∈ T, ∀ u ∈ T, r y = r u) → T.card ≤ m) :
    Y.card ≤ Fintype.card I * m := by
  have g := by_label Y univ (fun _ => True) r m (by simp) (by
    intro i _
    exact h (sel Y (fun v => True ∧ r v = i)) (fun _ e => (mem_sel.mp e).1) fun _ a _ b' => (mem_sel.mp a).2.2.trans (mem_sel.mp b').2.2.symm)
  rwa [all_count Y (by simp),card_univ] at g

private lemma banned (Y : Finset V) (x : V) (L : Finset C)
    (cap : ∀ u ∈ Y, count Y (fun v => c x v = c x u) ≤ m) :
    count Y (fun u => c x u ∈ L) ≤ L.card*m := by
  apply by_label Y L _ (c x) _ (fun _ _ a => a)
  intro i _
  by_cases e : ∃ u ∈ Y, c x u = i
  · obtain ⟨u,hu,rfl⟩ := e
    exact (smaller fun _ _ a => a.2).trans (cap u hu)
  have empty : sel Y (fun u => c x u ∈ L ∧ c x u = i) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro u hu
    exact e ⟨u,(mem_sel.mp hu).1,(mem_sel.mp hu).2.2⟩
  simp [count,empty]



private lemma light_cap (sub : Y ⊆ S) (light : ∀ y ∈ Y, Light c S m x y)
    (u : V) (hu : u ∈ Y) : count Y (fun v => c x v = c x u) ≤ m := by
  apply le_trans _ (light u hu).2
  exact card_le_card fun v hv => mem_nbr.mpr ⟨sub (mem_sel.mp hv).1,
    (light v (mem_sel.mp hv).1).1,mem_singleton.mpr (mem_sel.mp hv).2⟩



theorem two_views (H : Caps c S B b M) (P : Barrier c q) (sub : U ⊆ S)
    (su : Y ⊆ U) (hs : A ≤ m*m) (pos : 1 ≤ m)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A) (lim : Scar.Limited c S o m)
    (h : ∀ y ∈ Y, Light c S m x y ∧ Light c U m z y ∧ c x y ≠ c z y) :
    Y.card ≤ factor q * m := by
  have bound := fibres (Y := Y) (fun y => (P.rank x y,P.rank z y))
    (m := 3*(q+q)*m + 2*(q*m+q*m+1)+m) (by
      intro T st same
      let D (y : V) := P.L x y ∪ P.L z y
      let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c z u ∈ P.L z y
      refine local_bound H ((st.trans su).trans sub) hs norm lim D (fun y _ =>
        (card_union_le _ _).trans (Nat.add_le_add (P.bound _ _) (P.bound _ _))) g ?_ ?_
      · intro y _
        have a := banned T x (P.L x y) (light_cap ((st.trans su).trans sub)
          (fun u hu => (h u (st hu)).1))
        have b' := banned T z (P.L z y) (light_cap (st.trans su)
          (fun u hu => (h u (st hu)).2.1))
        apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
          (sel T (fun u => c x u ∈ P.L x y) ∪ sel T (fun u => c z u ∈ P.L z y)) from ?_))
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _)))
              (b'.trans (Nat.mul_le_mul_right _ (P.bound _ _))))) _)
        intro u hu
        obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
        · exact mem_insert.mpr (.inl e.symm)
        · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
        exact mem_insert_of_mem (mem_union_right _ (mem_sel.mpr ⟨tu,e⟩))
      intro y hy u hu ng _
      obtain ⟨xy,zy,_⟩ := h y (st hy)
      obtain ⟨xu,zu,ne⟩ := h u (st hu)
      have yu : y ≠ u := fun e => ng (.inl e)
      obtain ⟨a,b'⟩ := Prod.mk.inj (same y hy u hu)
      refine ⟨yu,?_⟩
      rcases P.cover x y u xy.1 xu.1 yu a with l|l|l
      · exact (ng (.inr (.inl l))).elim
      · exact mem_union_left _ l
      rcases P.cover z y u zy.1 zu.1 yu b' with r|r|r
      · exact (ng (.inr (.inr r))).elim
      · exact mem_union_right _ r
      exact (ne (l.symm.trans r)).elim)
  rw [Fintype.card_prod,Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left (q*q) pos,Nat.zero_le (q^3*m),Nat.zero_le (q^2*m),
    Nat.zero_le (q*m),Nat.zero_le m]

private def Mutual (c : V → V → C) (U : Finset V) (B : Finset C) (m : ℕ) (x y : V) :=
  c x y ∈ B ∧ m < (nbr c U {c x y} x).card ∧ m < (nbr c U {c x y} y).card

private lemma heavy (sub : U ⊆ S) (C0 : ∀ i ∈ B, mass c S {i} ≤ 2*A)
    (x : V) : count U (Mutual c U B m x) * m * m ≤ U.card * (2*A) := by
  let D := B.filter (fun i => m < (nbr c U {i} x).card)
  have cost : D.card * m ≤ U.card := by
    have f := below D m (f := fun i => (nbr c U {i} x).card)
      (fun _ h => (mem_filter.mp h).2.le)
    apply f.trans
    simp only [nbr,card_eq_sum_ones,sum_filter,mem_singleton]
    rw [sum_comm]
    have bnd (y : V) (_ : y ∈ U) :
        (∑ i ∈ D, if x ≠ y ∧ c x y = i then 1 else 0) ≤ 1 := by
      by_cases e : x = y
      · simp [e]
      simp [e]
      split <;> omega
    simpa using times U 1 bnd
  let F i := sel U (fun y => m < (nbr c U {i} y).card)
  have cap (i) (hi : i ∈ D) : (F i).card*m ≤ 2*A :=
    (below (F i) m (f := fun y => (nbr c U {i} y).card)
      fun y hy => (mem_sel.mp hy).2.le).trans
      ((total_rows sub (show F i ⊆ S from fun _ h => sub (mem_sel.mp h).1) _).trans
        (C0 _ (mem_filter.mp hi).1))
  have su : sel U (Mutual c U B m x) ⊆ D.biUnion F := by
    intro y hy
    obtain ⟨uy,b',a,g⟩ := mem_sel.mp hy
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨b',a⟩,mem_sel.mpr ⟨uy,g⟩⟩
  have h := Nat.mul_le_mul_right m ((card_le_card su).trans card_biUnion_le)
  rw [sum_mul] at h
  apply (Nat.mul_le_mul_right m (h.trans (times D _ cap))).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cost

private lemma charge (_sc : ∀ u v, c u v = c v u) (R : V → V → Prop)
    (hit : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → c x y ∈ B → R x y ∨ R y x ∨ Mutual c T B m x y)
    (r h : ℕ) (few : ∀ x ∈ U, count U (R x) ≤ r)
    (both' : ∀ x ∈ U, count U (Mutual c T B m x) ≤ h) :
    mass c U B ≤ U.card*(2*r+h) := by
  have step (x : V) (hx : x ∈ U) : (nbr c U B x).card ≤
      count U (R x) + (count U (fun y => R y x) + count U (Mutual c T B m x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨uy,ne,e⟩ := mem_nbr.mp hy
    rcases hit x hx y uy ne e with a|a|a
    · exact mem_union_left _ (mem_sel.mpr ⟨uy,a⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨uy,a⟩))
    exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨uy,a⟩))
  rw [mass_rows]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U R]
  linarith only [times U _ few,times U _ both']

private def Seen (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (x y : V) :=
  c x y ∈ B ∧ Light c S m x y

private lemma pack (H : Caps c S B b M) (P : Barrier c q) (sub : T ⊆ S)
    (hs : A ≤ m*m) (pos : 1 ≤ m)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A) (limit : Scar.Limited c S o m) :
    ∃ U ⊆ T, (∀ x ∈ S, count (T \ U) (Seen c S B m x) ≤ 8*(factor q*m)) ∧
      ∀ Z ⊆ S, U ⊆ Z → ∀ z : V,
        8*count U (Seen c Z Bᶜ m z) ≤ U.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ x ∈ S, count T (Seen c S B m x) ≤ 8*(factor q*m)
    · exact ⟨∅,empty_subset _,by simpa,by simp [count,sel]⟩
    push_neg at h
    obtain ⟨x,_,big⟩ := h
    let Y := sel T (Seen c S B m x)
    have sy : Y ⊆ T := fun _ g => (mem_sel.mp g).1
    have lt : T \ Y ⊂ T := by
      have n : 0 < Y.card := lt_of_le_of_lt (Nat.zero_le _) big
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by
        have j := card_sdiff_add_card_eq_card sy
        rw [e] at j; omega⟩
    obtain ⟨U,su,rest,low⟩ := ih _ lt (sdiff_subset.trans sub)
    refine ⟨Y ∪ U,union_subset sy (su.trans sdiff_subset),?_,?_⟩
    · rw [show T \ (Y ∪ U) = (T \ Y) \ U by ext; simp [and_assoc]]
      exact rest
    intro Z sz uz z
    have j := low Z sz (Subset.trans subset_union_right uz) z
    have lim : count Y (Seen c Z Bᶜ m z) ≤ factor q*m := by
      apply two_views (x := x) (z := z) H P sz
        ((show sel Y (Seen c Z Bᶜ m z) ⊆ Y from fun _ g => (mem_sel.mp g).1).trans
          (Subset.trans subset_union_left uz)) hs pos norm limit
      intro y hy
      obtain ⟨inY,cb,l⟩ := mem_sel.mp hy
      obtain ⟨_,b',g⟩ := mem_sel.mp inY
      exact ⟨g,l,fun e => mem_compl.mp cb (e ▸ b')⟩
    have dj : Disjoint Y U := Disjoint.mono_right su disjoint_sdiff
    change 8*(sel (Y ∪ U) (Seen c Z Bᶜ m z)).card ≤ _
    unfold count sel at *
    rw [filter_union,card_union_of_disjoint dj]
    have := card_union_le (Y.filter (Seen c Z Bᶜ m z)) (U.filter (Seen c Z Bᶜ m z))
    change 8 * (factor q*m) < Y.card at big
    omega

private lemma comparison (sc : ∀ x y, c x y = c y x) {x y : V}
    (xy : x ≠ y) (h : c x y ∈ B) :
    Seen c T B m x y ∨ Seen c T B m y x ∨ Mutual c T B m x y := by
  unfold Seen Light Mutual
  rw [sc y x]
  by_cases e : (nbr c T {c x y} x).card ≤ m
  · exact .inl ⟨h,xy,e⟩
  by_cases g : (nbr c T {c x y} y).card ≤ m
  · exact .inr (.inl ⟨h,xy.symm,g⟩)
  exact .inr (.inr ⟨h,by omega,by omega⟩)

private lemma small_union (H : Caps c S B b M) (P : Barrier c q) (su : U ⊆ S)
    (hs : 8*A ≤ m*m) (pos : 1 ≤ m)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A) (limit : Scar.Limited c S o m)
    (low : ∀ z, 8*count U (Seen c U Bᶜ m z) ≤ U.card) :
    U.card ≤ 2*(factor q*b+1) := by
  have lim (x : V) (hx : x ∈ U) : count U (Mutual c U Bᶜ m x) ≤ U.card/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    have h := heavy (c := c) (B := (Bᶜ).erase o) su
      (fun i hi => norm i (mem_erase.mp hi).1) (m := m) x
    have u : count U (Mutual c U Bᶜ m x) ≤ count U (Mutual c U ((Bᶜ).erase o) m x) := by
      apply smaller
      intro y _ g
      refine ⟨mem_erase.mpr ⟨?_,g.1⟩,g.2⟩
      intro e
      have x' := g.2.1
      rw [e] at x'
      exact not_lt_of_ge ((card_le_card (filter_subset_filter _ su)).trans (limit x (su hx))) x'
    have h := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)).trans h
    linarith only [h,Nat.mul_le_mul_left U.card hs]
  have ub := charge (B := Bᶜ) H.sym (Seen c U Bᶜ m)
    (fun _ _ _ _ => comparison H.sym) (U.card/8) (U.card/4)
    (fun x _ => by have := low x;omega) lim
  have top : mass c U B ≤ U.card*(factor q*b) := by
    rw [mass_rows]
    exact times U _ fun x hx => (card_le_card (filter_subset_filter _ su)).trans
      (one_view H P (su hx))
  have step (x : V) (_ : x ∈ U) :
      U.card ≤ (nbr c U B x).card + (nbr c U Bᶜ x).card + 1 := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_insert_le x _)
    apply card_le_card
    intro y hy
    by_cases e : x = y
    · exact mem_insert.mpr (.inl e.symm)
    apply mem_insert_of_mem
    by_cases g : c x y ∈ B
    · exact mem_union_left _ (mem_nbr.mpr ⟨hy,e,g⟩)
    exact mem_union_right _ (mem_nbr.mpr ⟨hy,e,mem_compl.mpr g⟩)
  have a := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← mass_rows,← mass_rows,sum_const,smul_eq_mul] at a
  rcases U.eq_empty_or_nonempty with rfl|ne
  · simp
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [a,ub,top,Nat.mul_le_mul_left U.card
    (show 2*(2*(U.card/8)+U.card/4) ≤ U.card by omega)]


noncomputable def chargeC (q : ℕ) := 32*factor q+4+4*(factor q+1)*factor q

theorem trimmed (H : Caps c S B b M) (P : Barrier c q)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A) (limit : Scar.Limited c S o m)
    (size : S.card ≤ n) (hs : 8*A ≤ m*m) (pos : 1 ≤ m)
    (price : m*n ≤ 2*b^2) (room : n*b ≤ m^3) : mass c S B ≤ chargeC q*b^2 := by
  obtain ⟨U,su,rest,low⟩ := pack H P Subset.rfl (by omega : A ≤ m*m) pos norm limit
  have bound := small_union H P su hs pos norm limit (low U su Subset.rfl)
  let T := S \ U
  have st : T ⊆ S := sdiff_subset
  have lim (x : V) (_ : x ∈ T) : count T (Mutual c S B m x) ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    have h := heavy (c := c) (Subset.refl S) H.small (m := m) x
    have u : count T (Mutual c S B m x) ≤ count S (Mutual c S B m x) :=
      card_le_card fun _ hy => mem_sel.mpr ⟨st (mem_sel.mp hy).1,(mem_sel.mp hy).2⟩
    linarith only [Nat.mul_le_mul_right (m*m) u,h,room,Nat.mul_le_mul_right b size]
  have inside := charge H.sym (Seen c S B m) (fun _ _ _ _ => comparison H.sym)
    _ _ (fun x hx => rest x (st hx)) lim
  have hsub : S \ T ⊆ U := by
    intro y hy
    obtain ⟨sy,no⟩ := mem_sdiff.mp hy
    exact of_not_not (fun e => no (mem_sdiff.mpr ⟨sy,e⟩))
  have out := (times (S \ T) _ (fun x hx => one_view H P (su (hsub hx)))).trans
    (Nat.mul_le_mul_right _ ((card_le_card hsub).trans bound))
  have li := inside.trans (Nat.mul_le_mul_right _ ((card_le_card st).trans size))
  apply (mass_drop H.sym B st).trans
  apply (Nat.add_le_add li (Nat.mul_le_mul_left _ out)).trans
  unfold chargeC
  linarith only [Nat.mul_le_mul_left (factor q) (Nat.le_self_pow (by decide : 2 ≠ 0) b),
    price,Nat.mul_le_mul_left (factor q) price]

theorem limit (H : Caps c S B b M) (P : Barrier c q)
    (norm : ∀ j, j ≠ o → mass c S {j} ≤ 2*A)
    (size : S.card ≤ n) (bn : b ≤ n) (cost : M*n ≤ b^3)
    (small : 8*A*n^2 ≤ b^4) (room : n^4 ≤ b^5) (_na : n ≤ A) :
    mass c S B ≤ (chargeC q+4*factor q)*b^2 := by
  let m := b^2/n+1
  have bp := H.pos
  have np : 1 ≤ n := bp.trans bn
  have mp : 1 ≤ m := Nat.succ_pos _
  have nb : n ≤ b^2 := by
    by_contra! e
    have v := Nat.pow_lt_pow_left e (by decide : 4 ≠ 0)
    rw [←pow_mul] at v
    exact not_lt_of_ge (room.trans (pow_le_pow_right₀ bp (by decide : 5 ≤ 2*4))) v
  have price : m*n ≤ 2*b^2 := by
    unfold m
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (b^2) n
    omega
  have base : b^2 ≤ m*n := by
    unfold m
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add np).le
  have hs : 8*A ≤ m*m := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos np 2)
    exact small.trans ((show b^4 = (b^2)^2 by ring).le.trans
      ((Nat.pow_le_pow_left base 2).trans_eq (by ring)))
  have cube : n*b ≤ m^3 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos np 3)
    linarith only [Nat.mul_le_mul_right b room,Nat.pow_le_pow_left base 3]
  let T := S.filter fun x => (nbr c S {o} x).card ≤ m
  have sub : T ⊆ S := filter_subset _ _
  have good : Scar.Limited c T o m := fun _ hx =>
    (card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp hx).2
  have total := cap_many H Subset.rfl (show S \ T ⊆ S from sdiff_subset) o (m := m)
    (fun x hx => (not_le.mp fun u => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,u⟩)).le)
  have few : (S \ T).card ≤ 2*b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos mp np)
    linarith only [Nat.mul_le_mul_right n total,cost,Nat.mul_le_mul_left b base]
  have old := trimmed (H.sub sub Subset.rfl) P (o:=o)
    (fun i hi => (mass_mono sub Subset.rfl).trans (norm i hi)) good
    ((card_le_card sub).trans size) hs mp price cube
  have out := (times (S \ T) _ (fun x hx => one_view H P (mem_sdiff.mp hx).1)).trans
    (Nat.mul_le_mul_right _ few)
  linarith only [old,out,mass_drop H.sym B sub]

end Rainbow.Bough
