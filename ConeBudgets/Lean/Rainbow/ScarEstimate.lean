import Rainbow.TreeTransfer
/- R49 variable cutoff, extended to q incident colours and q*s missing tips. -/
open Finset
namespace Rainbow.Scar
open Book
def Limited {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (o : C) (b : ℕ) : Prop :=
  ∀ x ∈ S, (nbr c S {o} x).card ≤ b
end Rainbow.Scar

/-! The exceptional set depends on the spine and on the current degree cutoff. -/
open Finset
namespace Rainbow.Scar
open Book

structure Relaxed {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (o : C) (q s : ℕ) where
  L : V → V → Finset C
  J : V → V → Finset C
  Z : V → V → Finset V
  size : ∀ x ∈ S, ∀ y ∈ S, (L x y).card ≤ q
  shortJ : ∀ x ∈ S, ∀ z ∈ S, (J x z).card ≤ q
  few : ∀ x ∈ S, ∀ y ∈ S, (Z x y).card ≤ q*s
  hit : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → y ≠ z → c x y ≠ o →
    (nbr c S {o} z).card ≤ s → z ∉ Z x y →
    c x z = c y z ∨ c x z ∈ L x y ∨ c y z ∈ L x y ∨
      (c x y ∈ J x z ∧ c x y ∈ J y z)

def Supply {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (o : C) (q : ℕ) := ∀ s, Nonempty (Relaxed c S o q s)

end Rainbow.Scar

/-! General estimates with an extra list indexed by the tip. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Scar
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}

lemma few_light (sym : ∀ x y, c x y = c y x) (P : Relaxed c S o q b) (sub : T ⊆ S) (lim : Limited c S o b)
    (light : ∀ x ∈ T, ∀ i, (nbr c T {i} x).card ≤ s) :
    T.card ≤ 3+(3*q+1)*s + (q+1)*b := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  let E (y z : V) := x = y ∨ y ∈ nbr c T (P.J x z) x
  have es (z : V) (hz : z ∈ T) : count T (fun y => E y z) ≤ q*s+1 := by
    have sub' : sel T (fun y => E y z) ⊆ insert x (nbr c T (P.J x z) x) :=
      fun _ h => mem_insert.mpr ((mem_sel.mp h).2.imp_left Eq.symm)
    exact (card_le_card sub').trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((row_palette fun i _ => light x hx i).trans
        (Nat.mul_le_mul_right _ (P.shortJ x (sub hx) z (sub hz)))) _))
  let extra := fun y => if y ∈ nbr c S {o} x then T.card else 0
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*q*s + count T (fun z => y ≠ z ∧ c x z = c y z) + count T (E y)
        + q*b + extra y := by
    by_cases e : c x y = o ∧ x ≠ y
    · have h : y ∈ nbr c S {o} x := mem_nbr.mpr ⟨sub hy,e.2,mem_singleton.mpr e.1⟩
      unfold extra
      rw [if_pos h]
      omega
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans (card_le_card_sdiff_add_card (s := T) (t := P.Z x y))
    apply Nat.add_le_add _ (P.few x (sub hx) y (sub hy))
    rw [add_assoc]
    let F := P.L x y
    have a : (nbr c T F x).card ≤ q*s := (row_palette fun i _ =>
      light x hx i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    have b' : (nbr c T F y).card ≤ q*s := (row_palette fun i _ =>
      light y hy i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    apply le_trans _ (Nat.add_le_add_right (show
        (({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y)).card ≤ 2+2*q*s from
      (card_union_le _ _).trans (by
        have := card_union_le (nbr c T F x) (nbr c T F y)
        have := card_insert_le x ({y} : Finset V)
        rw [card_singleton] at this
        linarith)) _)
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨hz,bad⟩ := mem_sdiff.mp hz
    simp only [mem_union,mem_sel]
    have goal : z ∈ ({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y) ∨ (y ≠ z ∧ c x z = c y z) ∨ E y z := by
      by_cases xz : x = z
      · exact .inl (by simp [xz])
      by_cases yz : y = z
      · exact .inl (by simp [yz])
      by_cases eq : x = y
      · exact .inr (.inl ⟨yz,by rw [eq]⟩)
      rcases P.hit x (sub hx) y (sub hy) z (sub hz) xz yz (fun h => e ⟨h,eq⟩)
        (lim z (sub hz)) bad with e|e|e|e
      · exact .inr (.inl ⟨yz,e⟩)
      · exact .inl (mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨hz,xz,e⟩)))
      · exact .inl (mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨hz,yz,e⟩)))
      · right; right
        by_cases a' : x = y
        · exact .inl a'
        exact .inr (mem_nbr.mpr ⟨hy,a',e.1⟩)
    simpa only [mem_union,hz,true_and] using goal
  have u := below T _ step
  have ee : (∑ y ∈ T, extra y) ≤ b*T.card := by
    unfold extra
    rw [sum_ite_mem,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (lim x (sub hx)))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,count_same sym,swap_count T T E] at u
  have t' := times T s fun z hz => light z hz (c x z)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [u,t',ee,times T _ es]

/-- Lists at both ends of an edge cost little in aggregate. -/
theorem small_row [Fintype C] (H : Caps c S B b A) (P : Relaxed c S o q b) (out : o ∉ B) (limO : Limited c S o b) (hx : x ∈ S) :
    (nbr c S B x).card ≤ (12*q+4)*b := by
  let U := nbr c S B x
  have hU : U ⊆ S := filter_subset _ _
  let D (y : V) := P.L x y ∪ P.J x y
  have short (y : V) (hy : y ∈ U) : (D y).card ≤ q+q :=
    (card_union_le _ _).trans (Nat.add_le_add (P.size x hx y (hU hy)) (P.shortJ x hx y (hU hy)))
  let f (y z : V) := y ≠ z ∧ c y z ∈ (univ : Finset C) ∧ c y z ∈ D y ∧ c y z ∈ D z
  let g (y z : V) := z ∈ P.Z x y ∨ y = z ∨ z ∈ nbr c S (D y ∩ B) x ∨ z ∈ nbr c S {c x y} y
  have gc (y : V) (hy : y ∈ U) : count U (g y) ≤ q*b+((q+q+1)*b+1) := by
    have lim := degree_bound H.sym (hU hy) (H.small _ (mem_nbr.mp hy).2.2)
    have low : (nbr c S (D y ∩ B) x).card ≤ (q+q)*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small _ (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (short y hy)))
    have sub : sel U (g y) ⊆ P.Z x y ∪ insert y (nbr c S (D y ∩ B) x ∪ nbr c S {c x y} y) := by
      intro z hz
      obtain ⟨_,h⟩ := mem_sel.mp hz
      exact mem_union.mpr (h.imp_right fun u => mem_insert.mpr (u.imp Eq.symm mem_union.mpr))
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (P.few x hx y (hU hy))
    exact (card_insert_le _ _).trans
      (by have := (card_union_le _ _).trans (Nat.add_le_add low lim)
          rw [Nat.add_mul,one_mul]; omega)
  have one (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (a : ¬g y z) (d : ¬g z y) :
      c y z ∈ D y := by
    obtain ⟨sz,xz,col⟩ := mem_nbr.mp hz
    have yz : y ≠ z := fun e => a (.inr (.inl e))
    have no : c x y ≠ o := fun e => out (e ▸ (mem_nbr.mp hy).2.2)
    have bad := a
    replace a := fun u => a (.inr u)
    replace d := fun u => d (.inr u)
    rcases P.hit x hx y (hU hy) z sz xz yz no (limO z sz) (fun h => bad (.inl h)) with e|e|e|e
    · exact (d (.inr (.inr (mem_nbr.mpr ⟨hU hy,yz.symm,
        mem_singleton.mpr ((H.sym z y).trans e.symm)⟩)))).elim
    · exact (a (.inr (.inl (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨mem_union_left _ e,col⟩⟩)))).elim
    · exact mem_union_left _ e
    · obtain ⟨sy,xy,cl⟩ := mem_nbr.mp hy
      exact (d (.inr (.inl (mem_nbr.mpr ⟨sy,xy,mem_inter.mpr
        ⟨mem_union_right _ e.1,cl⟩⟩)))).elim
  have step (y : V) (hy : y ∈ U) :
      U.card ≤ count U (f y) + (count U (g y) + count U (fun z => g z y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases a : g y z
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hz,a⟩))
    by_cases d : g z y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hz,d⟩))
    exact mem_union_left _ (mem_sel.mpr ⟨hz,fun e => a (.inr (.inl e)),mem_univ _,
      one y hy z hz a d, (H.sym y z).symm ▸ one z hz y hy d a⟩)
  have ff : (∑ y ∈ U, count U (f y)) ≤ 3*U.card*(q+q)*b :=
    both hU D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
  have gg := times U _ gc
  have u := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U g] at u
  change U.card ≤ _
  by_cases hu : U.card = 0
  · simp [hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hu)
  linarith only [u,ff,gg,Nat.mul_le_mul_left U.card H.pos]
lemma bright_size (sym : ∀ x y, c x y = c y x) (P : Relaxed c S o q b) (sub : T ⊆ S) (lim : Limited c S o b)
    (a : ℕ) : T.card ≤ (Bright c T a).card + (3+(3*q+1)*(10*a)+(q+1)*b) := by
  have h : T \ Bright c T a ⊆ T := sdiff_subset
  have e := few_light sym P (h.trans sub) lim (s := 10*a) (by
    intro x hx i
    apply le_trans (card_le_card (filter_subset_filter _ h))
    exact le_of_not_gt (fun u => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨h hx,i,u⟩)))
  have := card_le_card_sdiff_add_card (s := T) (t := Bright c T a)
  omega

end Rainbow.Scar

/-! The cost of missing small edges to a layer of star centres.
An exceptional spine spends a frequently occurring colour at its first
endpoint. Its second list is used in the opposite summation direction. -/
open Finset
namespace Rainbow.Scar
open Rainbow.Book

variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W : Finset V} {B : Finset C} {b A q m a s : ℕ} {x v : V} {i : C}
open scoped Classical
variable {o : C}

omit [DecidableEq V] in
private lemma freq_cap {D : V → Finset C} (small : ∀ x ∈ T, (D x).card ≤ q)
    (hi : T.card ≤ m*a) (pa : 0 < a) :
    (popular T D a).card ≤ m*q := by
  have e := pop_bound T D a small
  apply Nat.le_of_mul_le_mul_right _ pa
  linarith only [e,Nat.mul_le_mul_right q hi,Nat.zero_le (popular T D a).card]

noncomputable def lists (P : Relaxed c S o q s) (T : Finset V) (a : ℕ) (x : V) :=
  popular T (P.L x) a

lemma short_lists (P : Relaxed c S o q s) (sub : T ⊆ S) (hx : x ∈ S)
    (hi : T.card ≤ m*a) (pa : 0 < a) : (lists P T a x).card ≤ m*q :=
  freq_cap (fun _ h => P.size x hx _ (sub h)) hi pa

private def Expensive (P : Relaxed c S o q s) (T : Finset V) (a : ℕ) (x v : V) :=
  ∃ j ∈ popular T (fun z => P.J z v) a, a < (nbr c T {j} x).card

private lemma expensive_count (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (hv : v ∈ S) (hi : T.card ≤ m*a) (pa : 0 < a) (ha : A ≤ a*s) :
    count S (fun x => Expensive P T a x v) ≤ (m*q)*(2*s) := by
  let D := popular T (fun z => P.J z v) a
  have d : D.card ≤ m*q := freq_cap (fun _ h => P.shortJ _ (sub h) v hv) hi pa
  let E (j : C) := sel S fun x => a < (nbr c T {j} x).card
  have e (j : C) (_hj : j ∈ D) : (E j).card ≤ 2*s := by
    have cap := cap_many H sub (show E j ⊆ S from fun _ h => (mem_sel.mp h).1)
      j (m := a) (fun _ h => (mem_sel.mp h).2.le)
    apply Nat.le_of_mul_le_mul_right _ pa
    linarith only [cap,ha]
  have su : sel S (fun x => Expensive P T a x v) ⊆ D.biUnion E := by
    intro x hx
    obtain ⟨sx,j,hj,ex⟩ := mem_sel.mp hx
    exact mem_biUnion.mpr ⟨j,hj,mem_sel.mpr ⟨sx,ex⟩⟩
  exact (card_le_card su).trans ((card_biUnion_le_card_mul D E _ e).trans
    (Nat.mul_le_mul_right _ d))

private lemma dichotomy (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (hx : x ∈ S) (hv : v ∈ S)
    (big : Star c T ((q+1)*a) v i) (pa : 0 < a)
    (lim : Limited c S o a) (available : (nbr c S {o} v).card ≤ s)
    (rare : count T (fun z => v ∈ P.Z x z) ≤ a)
    (xv : x ≠ v) (ne : c x v ≠ i) (miss : c x v ∉ lists P T a x) :
    i ∈ lists P T a x ∨ Expensive P T a x v := by
  by_contra! no
  let g (z : V) := x ≠ z ∧ c x z ∈ P.J x v ∧ c x z ∈ P.J z v
  have few : count T g ≤ q*a := by
    refine le_trans (by_label T (P.J x v) g (c x) a (fun _ _ h => h.2.1) ?_)
      (Nat.mul_le_mul_right _ (P.shortJ x hx v hv))
    intro j _
    by_cases h : j ∈ popular T (fun z => P.J z v) a
    · apply le_trans _ (le_of_not_gt (fun u => no.2 ⟨j,h,u⟩))
      apply card_le_card
      intro z hz
      obtain ⟨tz,⟨xz,_,_⟩,eq⟩ := mem_sel.mp hz
      exact mem_nbr.mpr ⟨tz,xz,mem_singleton.mpr eq⟩
    apply le_trans _ (le_of_not_gt (mt mem_pop.mpr h))
    apply smaller
    rintro z _ ⟨⟨_,_,e⟩,rfl⟩
    exact e
  let F (d : C) := sel T fun z => d ∈ P.L x z
  have f (d : C) (hd : d ∉ lists P T a x) : (F d).card ≤ a :=
    le_of_not_gt (mt mem_pop.mpr hd)
  let D := nbr c S {o} x ∪ sel T (fun z => v ∈ P.Z x z)
  have dd : D.card ≤ a+a := (card_union_le _ _).trans (Nat.add_le_add (lim x hx) rare)
  have su : nbr c T {i} v ⊆ D ∪ insert x ((F (c x v) ∪ F i) ∪ sel T g) := by
    intro z hz
    obtain ⟨tz,vz,eq⟩ := mem_nbr.mp hz
    by_cases e : z ∈ D
    · exact mem_union_left _ e
    apply mem_union_right
    by_cases xz : x = z
    · exact mem_insert.mpr (.inl xz.symm)
    apply mem_insert_of_mem
    have live : c x z ≠ o := fun u =>
      e (mem_union_left _ (mem_nbr.mpr ⟨sub tz,xz,mem_singleton.mpr u⟩))
    have hit := P.hit x hx z (sub tz) v hv xv vz.symm live available
      (fun u => e (mem_union_right _ (mem_sel.mpr ⟨tz,u⟩)))
    rw [H.sym z v,mem_singleton.mp eq] at hit
    rcases hit with h|h|h|h
    · exact (ne h).elim
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨tz,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨tz,h⟩))
    · exact mem_union_right _ (mem_sel.mpr ⟨tz,xz,h⟩)
  have bound := (card_le_card su).trans ((card_union_le _ _).trans
    (Nat.add_le_add dd ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (f _ miss) (f _ no.1))) few)) _))))
  unfold Book.Star at big
  linarith only [bound,big,pa,Nat.zero_le (q*a)]

/-- The omission budget sums over *all* possible external vertices x. -/
theorem unlisted [Fintype C] (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (sw : W ⊆ T) (big : ∀ v ∈ W, ∃ i, Star c T ((q+1)*a) v i)
    (hi : T.card ≤ m*a) (ab : b ≤ a) (ha : A ≤ a*s)
    (lim : Limited c S o b) (available : ∀ v ∈ W, (nbr c S {o} v).card ≤ s) :
    (∑ x ∈ S, count W (fun v => x ≠ v ∧ c x v ∈ B ∧ c x v ∉ lists P T a x))
      ≤ S.card*(m*(4*q)*s) := by
  let r (v : V) := if h : v ∈ W then (big v h).choose else c v v
  have large : ∀ v ∈ W, Star c T ((q+1)*a) v (r v) := fun v hv => by
    simpa only [r,dif_pos hv] using (big v hv).choose_spec
  have ws := sw.trans sub
  have pa := H.pos.trans ab
  let f (x v : V) := r v ∈ lists P T a x
  let g := Expensive P T a
  have fc (x : V) (hx : x ∈ S) : count W (f x) ≤ m*q*s := by
    apply le_trans _ (Nat.mul_le_mul_right _ (short_lists P sub hx hi pa))
    apply by_label W (lists P T a x) (f x) r s (fun _ _ h => h)
    intro j _
    exact (smaller (fun _ _ h => h.2)).trans (star_fiber H sub ws (a:=a) (r:=r) (fun v hv => by
      have g := large v hv
      unfold Book.Star at *
      rw [add_mul,one_mul] at g
      omega) pa ha j)
  have gc (v : V) (hv : v ∈ W) : count S (fun x => g x v) ≤ (m*q)*(2*s) :=
    expensive_count H P sub (ws hv) hi pa ha
  let h (x v : V) := a < count T (fun z => v ∈ P.Z x z)
  have hc (x : V) (hx : x ∈ S) : count W (h x) ≤ m*(q*s) := by
    have e := below (sel W (h x)) a (f := fun v => count T (fun z => v ∈ P.Z x z))
      (fun _ hv => (show a < _ from (mem_sel.mp hv).2).le)
    rw [swap_count _ _ (fun v z => v ∈ P.Z x z)] at e
    have bnd := times T (q*s) (f := fun z => count (sel W (h x)) (fun v => v ∈ P.Z x z))
      (fun z hz => (card_le_card (show sel (sel W (h x)) (fun v => v ∈ P.Z x z) ⊆ P.Z x z from
        fun _ Hv => (mem_sel.mp Hv).2)).trans (P.few x hx z (sub hz)))
    apply Nat.le_of_mul_le_mul_right _ pa
    exact (e.trans (bnd.trans (Nat.mul_le_mul_right _ hi))).trans_eq (by ring)
  have step (x : V) (hx : x ∈ S) :
      count W (fun v => x ≠ v ∧ c x v ∈ B ∧ c x v ∉ lists P T a x) ≤
        count W (f x) + count W (g x) + count W (h x) := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v hv
    obtain ⟨wv,xv,col,miss⟩ := mem_sel.mp hv
    by_cases ex : h x v
    · exact mem_union_right _ (mem_sel.mpr ⟨wv,ex⟩)
    apply mem_union_left
    have nr := not_small H (ws wv) sub (i := r v) (by
      have h := large v wv
      unfold Book.Star at h
      rw [add_mul,one_mul] at h
      omega)
    have h := dichotomy H P sub hx (ws wv) (large v wv) pa
      (fun z hz => (lim z hz).trans ab) (available v wv) (le_of_not_gt ex) xv (fun e => nr (e ▸ col)) miss
    exact mem_union.mpr (h.imp (fun u => mem_sel.mpr ⟨wv,u⟩) (fun u => mem_sel.mpr ⟨wv,u⟩))
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,swap_count S W g]
  have e := (times W _ gc).trans (Nat.mul_le_mul_right _ (card_le_card ws))
  linarith only [e,times S _ fc,times S _ hc]

end Rainbow.Scar
/-! Combine the lists on successively smaller vertex sets. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Scar
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}

noncomputable def width (q : ℕ) := 200*(q+1)^2
noncomputable def penalty (q : ℕ) := 100*(width q)^3

private lemma potential (u v b A d e K : ℕ)
    (hp : 0 < b) (h : 4*v ≤ u) (h' : b ≤ u)
    (old : b*(v+b)*e ≤ v*K*A) (inc : 8*u*d ≤ K*A) :
    b*(u+b)*(d+e) ≤ u*K*A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v+b by omega)
  have a : (v+b)*(u+b)*d ≤ (u-v)*K*A := by
    calc
      _ ≤ (2*u)*(2*u)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (u-v)*(8*u*d) := by
        have : u ≤ 2*(u-v) := by omega
        linarith only [Nat.mul_le_mul_right (u*d) this]
      _ ≤ _ := by rw [mul_assoc (u-v) K]; exact Nat.mul_le_mul_left _ inc
  have eq : (u-v)+v = u := Nat.sub_add_cancel (by omega)
  linarith only [Nat.mul_le_mul_left b a,Nat.mul_le_mul_left (u+b) old,
    congrArg (fun z : ℕ => z*b*K*A) eq]

/-- Accumulated lists on successive sets of decreasing size. The bound
on the list length is deliberately coarser than logarithmic. -/
theorem layers [Fintype C] (H : Caps c S B b A) (supply : Supply c S o q) (lim : Limited c S o b) (cap : S.card ≤ A)
    (sub : T ⊆ S) :
    ∃ U ⊆ T, U.card ≤ width q*b ∧ ∃ (D : V → Finset C) (L : ℕ),
      L^2*b ≤ 16*(width q*q)^2*T.card ∧ (∀ x ∈ S, (D x).card ≤ L) ∧
      b*(T.card+b)*(∑ x ∈ S, count (T \ U)
        (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x)) ≤ T.card*penalty q*(A*S.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ width q*b
    · exact ⟨T,Subset.rfl,sm,fun _ => ∅,0,by simp,by simp,by simp [count,sel]⟩
    let M := width q
    let a := T.card/M
    have pm : 1 ≤ M := by unfold M width; nlinarith only [Nat.zero_le q,Nat.zero_le (q^2)]
    have ab : b ≤ a := (Nat.le_div_iff_mul_le pm).mpr (by rw [mul_comm]; exact (not_le.mp sm).le)
    have pa := H.pos.trans ab
    have lo : M*a ≤ T.card := Nat.mul_div_le _ _
    have aT : a ≤ T.card := Nat.div_le_self _ _
    have hi : T.card ≤ 2*M*a := by
      have h : T.card < T.card/M*M + M := Nat.lt_div_mul_add pm
      have h' : M ≤ M*a := Nat.le_mul_of_pos_right _ pa
      rw [mul_comm (T.card/M)] at h
      change T.card < M*a+M at h
      linarith
    let s := A/a+1
    obtain ⟨P⟩ := supply s
    obtain ⟨P₀⟩ := supply b
    have ha : A ≤ a*s := by
      have e : A < A/a*a+a := Nat.lt_div_mul_add pa
      unfold s
      rw [mul_add,mul_comm a (A/a),mul_one]
      exact e.le
    let Bad := sel T fun v => s < (nbr c S {o} v).card
    have small : Bad.card ≤ 2*a := by
      have hs : 0 < s := Nat.succ_pos _
      have cs := cap_many H (Subset.refl S)
        (show Bad ⊆ S from fun _ h => sub (mem_sel.mp h).1) o (m := s)
        (fun _ h => (show s < _ from (mem_sel.mp h).2).le)
      apply Nat.le_of_mul_le_mul_right _ hs
      linarith only [cs,ha]
    let W := Bright c T ((q+1)*a) \ Bad
    let R := T \ W
    have sw : W ⊆ T := fun _ h => (mem_sel.mp (mem_sdiff.mp h).1).1
    have sr : R ⊆ T := sdiff_subset
    have half : 4*R.card ≤ T.card := by
      have d : (Bright c T ((q+1)*a)).card ≤ W.card + Bad.card := card_le_card_sdiff_add_card
      have h := bright_size H.sym P₀ sub lim ((q+1)*a)
      have e : R.card + W.card = T.card := card_sdiff_add_card_eq_card sw
      unfold M width at lo
      linarith only [e,d,small,h,lo,pa,ab,Nat.mul_le_mul_left q ab,Nat.zero_le (q*a),Nat.zero_le (q^2*a)]
    obtain ⟨U,su,small,D,L,bd,short,old⟩ :=
      ih R (Finset.ssubset_iff_subset_ne.mpr ⟨sr,fun e => by have := congrArg Finset.card e; omega⟩) (sr.trans sub)
    let J := lists P T a
    have jj (x : V) (hx : x ∈ S) : (J x).card ≤ 2*M*q := short_lists P sub hx hi pa
    refine ⟨U,su.trans sr,small,fun x => J x ∪ D x,2*M*q+L,?_,?_,?_⟩
    · have z : (2*M*q+L)^2*b ≤ 2*(2*M*q)^2*b + 2*L^2*b := by
        apply le_trans (Nat.mul_le_mul_right b (show (2*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by
          have t := sq_nonneg ((2:ℤ)*M*q-L)
          exact_mod_cast (show ((2:ℤ)*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by linarith))) (by ring_nf; exact le_rfl)
      change L^2*b ≤ 16*(M*q)^2*R.card at bd
      change _ ≤ 16*(M*q)^2*T.card
      linarith only [z,bd,Nat.mul_le_mul_left ((M*q)^2) half,
        Nat.mul_le_mul_left ((M*q)^2) (ab.trans aT)]
    · exact fun x hx => (card_union_le _ _).trans (Nat.add_le_add (jj x hx) (short x hx))
    let f (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x
    have hsa : a*s ≤ 2*A := by
      have := aT.trans ((card_le_card sub).trans cap)
      unfold s
      rw [mul_add,mul_one]
      have := Nat.mul_div_le A a
      omega
    have h := unlisted H P sub sw (fun _ h => (mem_sel.mp (mem_sdiff.mp h).1).2) hi ab ha lim
      (fun v h => le_of_not_gt fun e => (mem_sdiff.mp h).2 (mem_sel.mpr ⟨sw h,e⟩))
    have inc : 8*T.card*(∑ x ∈ S, count W (f x)) ≤ penalty q*(A*S.card) := by
      calc
        _ ≤ 8*(2*M*a)*(S.card*(2*M*(4*q)*s)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) h
        _ = 32*M^2*(4*q)*(a*s)*S.card := by ring
        _ ≤ 32*M^2*M*(2*A)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by unfold M width; nlinarith only [Nat.zero_le q,Nat.zero_le (q^2)])) hsa)
        _ ≤ _ := by
          change _ ≤ 100*M^3*(A*S.card)
          linarith only [Nat.zero_le (M^3*A*S.card)]
    have hsub (x : V) : sel (T \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x ∪ D x) ⊆
        sel W (f x) ∪ sel (R \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x) := by
      intro y hy
      obtain ⟨u,ne,col,no⟩ := mem_sel.mp hy
      obtain ⟨ty,nu⟩ := mem_sdiff.mp u
      by_cases w : y ∈ W
      · exact mem_union_left _ (mem_sel.mpr ⟨w,ne,col,fun e => no (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ty,w⟩,nu⟩,
        ne,col,fun e => no (mem_union_right _ e)⟩)
    have e := sum_le_sum (s := S) (fun x _ => (card_le_card (hsub x)).trans (card_union_le _ _))
    rw [sum_add_distrib] at e
    exact (Nat.mul_le_mul_left _ e).trans
      (potential _ _ _ _ _ _ _ H.pos half (ab.trans aT) old inc)
end Rainbow.Scar

end
/-! Assembling the multi-scale estimate and forcing the square of the five-vertex path. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Scar
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}

open Filter

noncomputable def coeff (q : ℕ) := 24*(width q*q) + 2*(width q*(12*q+4)+penalty q) + 1

private lemma product_bound {L : ℕ} (hb : 0 < b)
    (h : L^2*b ≤ 16*(width q*q)^2*n) (room : n^3 ≤ b^4) :
    n*L*(Nat.sqrt b+1) ≤ 8*(width q*q)*b^2 := by
  have f : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa using hb)
  have sq : (Nat.sqrt b+1)^2 ≤ 4*b := by
    have g := Nat.pow_le_pow_left (show Nat.sqrt b+1 ≤ 2*Nat.sqrt b by omega) 2
    linarith only [g,Nat.sqrt_le' b]
  apply (Nat.mul_self_le_mul_self_iff).mp
  calc
    _ = n^2*L^2*(Nat.sqrt b+1)^2 := by ring
    _ ≤ n^2*L^2*(4*b) := Nat.mul_le_mul_left _ sq
    _ = 4*n^2*(L^2*b) := by ring
    _ ≤ 4*n^2*(16*(width q*q)^2*n) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left (64*(width q*q)^2) room]

/-- Small-colour mass bound from bounded lists on spines and incident edges. -/
theorem gem_bound (H : Caps c S B b A) (supply : Supply c S o q) (out : o ∉ B) (lim : Limited c S o b)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4) :
    mass c S B ≤ coeff q*b^2 := by
  obtain ⟨U,su,small,D,L,bd,short,old⟩ := layers H supply lim cap (Subset.refl S)
  obtain ⟨P⟩ := supply b
  let R (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y
  let bad (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x
  let Z (x y : V) := (x ∈ U ∧ y ∈ nbr c S B x) ∨ (y ∈ S \ U ∧ bad x y)
  have both' : (∑ x ∈ S, count S (R x)) ≤ 24*(width q*q)*b^2 := by
    apply le_trans (both (Subset.refl S) D H.small short (Nat.lt_succ_sqrt b).le)
    linarith only [product_bound H.pos bd room]
  have loss : (∑ x ∈ S, count (S \ U) (bad x)) ≤ penalty q*b^2 := by
    have p := old
    apply Nat.le_of_mul_le_mul_left _ H.pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card+b by have := H.pos; omega)
    change b*(S.card+b)*(∑ x ∈ S, count (S \ U) (bad x)) ≤ _ at p
    linarith only [p,Nat.mul_le_mul_left (S.card*penalty q) size,Nat.zero_le (penalty q*b^4)]
  have endcost : (∑ x ∈ S, (if x ∈ U then (nbr c S B x).card else 0)) ≤
      width q*(12*q+4)*b^2 := by
    rw [sum_ite_mem,inter_eq_right.mpr su]
    apply le_trans (times U _ (fun x hx => small_row H P out lim (su hx)))
    exact (Nat.mul_le_mul_right _ small).trans (by ring_nf; exact le_rfl)
  have zz : (∑ x ∈ S, count S (Z x)) ≤ (width q*(12*q+4)+penalty q)*b^2 := by
    have step (x : V) : count S (Z x) ≤
        (if x ∈ U then (nbr c S B x).card else 0) + count (S \ U) (bad x) := by
      by_cases h : x ∈ U
      · rw [if_pos h]
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro y hy
        obtain ⟨_,u|v⟩ := mem_sel.mp hy
        · exact mem_union_left _ u.2
        · exact mem_union_right _ (mem_sel.mpr v)
      · rw [if_neg h,zero_add]
        exact card_le_card fun y hy => mem_sel.mpr
          ((mem_sel.mp hy).2.resolve_left (fun u => h u.1))
    apply le_trans (sum_le_sum (fun x _ => step x))
    rw [sum_add_distrib,add_mul]
    exact Nat.add_le_add endcost loss
  have step (x : V) (hx : x ∈ S) : (nbr c S B x).card ≤
      count S (R x) + (count S (Z x) + count S (fun y => Z y x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨sy,ne,col⟩ := mem_nbr.mp hy
    have col' : c y x ∈ B := (H.sym x y) ▸ col
    by_cases i : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,.inl ⟨i,hy⟩⟩))
    by_cases j : y ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inl ⟨j,mem_nbr.mpr ⟨hx,ne.symm,col'⟩⟩⟩))
    by_cases l : c x y ∈ D x
    · by_cases r' : c x y ∈ D y
      · exact mem_union_left _ (mem_sel.mpr ⟨sy,ne,col,l,r'⟩)
      rw [H.sym] at r'
      exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inr ⟨mem_sdiff.mpr ⟨hx,i⟩,ne.symm,col',r'⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,
      .inr ⟨mem_sdiff.mpr ⟨sy,j⟩,ne,col,l⟩⟩))
  rw [mass_rows]
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,← swap_count S S Z]
  unfold coeff
  linarith only [both',zz,Nat.zero_le (b^2)]

end Rainbow.Scar

end

/-! Bounds in a host with one colour declared unusable. -/
open Finset
namespace Rainbow.Scar
open Book
variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S T : Finset V} {B : Finset C} {o : C} {b A q t : ℕ}

theorem medium_damage (H : Caps c S B b A) (out : o ∉ B)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (supply : ∀ T ⊆ S, Supply c T o q) :
    mass c S B ≤ (coeff q+4)*b^2 := by
  let T := S.filter fun x => (nbr c S {o} x).card ≤ b
  have sub : T ⊆ S := filter_subset _ _
  have lim : Limited c T o b := fun _ hx =>
    (card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp hx).2
  have total := cap_many H Subset.rfl (show S \ T ⊆ S from sdiff_subset) o (m := b)
    (fun x hx => (not_le.mp fun u => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,u⟩)).le)
  have h : (S \ T).card*S.card ≤ 2*b^2 := by
    apply Nat.le_of_mul_le_mul_right _ H.pos
    linarith only [Nat.mul_le_mul_right S.card total,size]
  have d := gem_bound (H.sub sub Subset.rfl) (supply T sub) out lim
    ((card_le_card sub).trans cap) ((Nat.mul_le_mul_left _ (card_le_card sub)).trans size)
    ((Nat.pow_le_pow_left (card_le_card sub) _).trans room)
  have cost := times (S \ T) S.card (f := fun x => (nbr c S B x).card)
    (fun _ _ => card_filter_le ..)
  linarith only [mass_drop H.sym B sub,h,cost,d]

end Rainbow.Scar
