import Rainbow.Holes
import Rainbow.Simultaneous
import Rainbow.Model
import Rainbow.UpperCuts

/-!
A converse for every prespecified deletion graph. The edges to be removed
can absorb the entire remainder of the colour distribution. Until the
last step they are never spent.

The allocation and upper-half helpers are from Rainbow.AnyBudget.
-/
noncomputable section
namespace Rainbow.Damage
open Finset Link Routes
open scoped Classical

def Cyclic {W : Type*} (G : W → W → Prop) : Prop :=
  ∃ X : Finset W, X.Nonempty ∧ ∀ x ∈ X, ∃ y ∈ X, ∃ z ∈ X,
    y ≠ z ∧ x ≠ y ∧ x ≠ z ∧ G x y ∧ G x z

/-- Every nonempty induced subgraph of the surviving graph has a vertex
whose incident edges have at most one colour. -/
def Peels {V C : Type*} (c : V → V → C) (D : V → V → Prop) : Prop :=
  ∀ T : Finset V, T.Nonempty → ∃ x ∈ T, ∃ i : C, ∀ y ∈ T, x ≠ y → ¬ D x y → c x y = i

theorem Peels.blocks {V C W : Type*} {c : V → V → C} {D : V → V → Prop} {G : W → W → Prop}
    (peel : Peels c D) (cycle : Cyclic G) :
    ¬ ∃ f : W → V, Function.Injective f ∧ Unique c G f ∧ ∀ x y, G x y → ¬ D (f x) (f y) := by
  rintro ⟨f,inj,diff,live⟩
  obtain ⟨X,hX,core⟩ := cycle
  obtain ⟨t,ht,i,h⟩ := peel _ (hX.image f)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,z,hz,yz,xy,xz,a,b⟩ := core x hx
  have e := h _ (mem_image_of_mem f hy) (inj.ne xy) (live x y a)
  have l := h _ (mem_image_of_mem f hz) (inj.ne xz) (live x z b)
  rcases diff x y a x z b (e.trans l.symm) with u|u
  · exact yz u.2
  exact xz u.1

variable {V : Type*} [LinearOrder V] [Fintype V] {k n : ℕ}

private noncomputable def holes (D : V → V → Prop) :=
  (univ ×ˢ univ).filter (fun p : V × V => p.1 ≠ p.2 ∧ D p.1 p.2)

private noncomputable def fringe (D : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter fun y => x ≠ y ∧ ¬ D x y

private noncomputable def active (D : V → V → Prop) (S : Finset V) :=
  (S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ D p.1 p.2)

private noncomputable def frame (D : V → V → Prop) (S : Finset V) :=
  holes D ∪ active D S

private noncomputable def toll (c : V → V → Fin k) (P : Finset (V × V)) (i : Fin k) :=
  (P.filter fun p => c p.1 p.2 = i).card

private lemma hole_count (D : V → V → Prop) :
    (holes D).card = volume univ (fun x y => x ≠ y ∧ D x y) := by
  simp only [holes,volume,Book.count,Book.sel,card_eq_sum_ones,sum_filter,sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split_ifs <;> rfl

private lemma pay_min (hk : 1 ≤ k) (D : V → V → Prop) (S : Finset V) (ne : S.Nonempty)
    (w : Fin k → ℕ) (ws : 2*(∑ i, w i) = (frame D S).card)
    (big : (k-1)*(k-2) ≤ (holes D).card) :
    ∃ x ∈ S, ∃ i, (fringe D S x).card ≤ w i := by
  obtain ⟨x,hx,low⟩ := exists_min_image S (fun x => (fringe D S x).card) ne
  let d := (fringe D S x).card
  have le : d+1 ≤ S.card := by
    have sub : fringe D S x ⊆ S.erase x := fun _ hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.1.symm,(mem_filter.mp hy).1⟩
    have := card_le_card sub
    have := card_erase_add_one hx
    unfold d
    omega
  have weight : (d+1)*d ≤ (active D S).card := by
    have eq : (active D S).card = ∑ y ∈ S, (fringe D S y).card := by
      simp only [active,fringe,card_eq_sum_ones,sum_filter,sum_product]
    rw [eq]
    exact (Nat.mul_le_mul_right d le).trans (Book.below S _ low)
  have dis : Disjoint (holes D) (active D S) := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp b).2.2 (mem_filter.mp a).2.2
  unfold frame at ws
  rw [card_union_of_disjoint dis] at ws
  have price : 2*(k*d) ≤ k*(k-1)+(d+1)*d := by
    have e : k*(k-1)+k = k*k := by
      calc
        _ = k*((k-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hk]
    rcases le_or_gt k d with h|h
    · nlinarith only [e,h,sq_nonneg ((d:ℤ)-k)]
    have mul : (d+1)*(k-d)+(d+1)*d = (d+1)*k := by
      rw [← mul_add,Nat.sub_add_cancel h.le]
    have prod := Nat.mul_le_mul_left (k-d) (show d+1 ≤ k by omega)
    rw [mul_comm (k-d) (d+1),mul_comm (k-d) k] at prod
    have eq : k*(k-d)+k*d = k*k := by rw [← mul_add,Nat.sub_add_cancel h.le]
    nlinarith only [e,prod,mul,eq]
  have save : k*(k-1)+2 = (k-1)*(k-2)+2*k := by
    by_cases h : k = 1
    · subst k; rfl
    have h₁ : k-1+1 = k := by omega
    have h₂ : k-2+2 = k := by omega
    nlinarith only [h₁,congrArg ((k-1) * ·) h₂]
  refine ⟨x,hx,?_⟩
  by_contra! fail
  have strict : (∑ i, (w i+1)) ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => fail i
  simp [sum_add_distrib] at strict
  omega

private lemma fill_reserved (hk : 1 ≤ k) (D : V → V → Prop) (sym : ∀ x y, D x y ↔ D y x)
    (w : Fin k → ℕ) (ws : 2*(∑ i, w i) = (holes D).card) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧ ∀ i, toll c (holes D) i = 2*w i := by
  let U := (holes D).filter fun p => p.1 < p.2
  have flip : ∀ x y, (x,y) ∈ holes D → (y,x) ∈ holes D ∧ x ≠ y := by
    intro x y h
    obtain ⟨ne,l⟩ := (mem_filter.mp h).2
    exact ⟨mem_filter.mpr ⟨by simp,ne.symm,(sym _ _).mp l⟩,ne⟩
  have ht : (holes D).card = 2*U.card := upper_half _ flip
  obtain ⟨f,hf⟩ := allocate (V := V × V) ⟨0,hk⟩ w univ U (by omega)
  let c : V → V → Fin k := fun x y => f (min x y, max x y)
  have sc (x y : V) : c x y = c y x := by unfold c; rw [min_comm,max_comm]
  refine ⟨c,sc,fun i => ?_⟩
  let P := (holes D).filter fun p => c p.1 p.2 = i
  have h : ∀ x y, (x,y) ∈ P → (y,x) ∈ P ∧ x ≠ y := by
    intro x y he
    obtain ⟨hd,hc⟩ := mem_filter.mp he
    exact ⟨mem_filter.mpr ⟨(flip _ _ hd).1,(sc y x).trans hc⟩,(flip _ _ hd).2⟩
  have he : P.filter (fun p => p.1 < p.2) = U.filter (fun p => f p = i) := by
    ext ⟨x,y⟩
    by_cases hxy : x < y
    · simp [U,P,c,hxy,min_eq_left hxy.le,max_eq_right hxy.le]
    · simp [U,P,hxy]
  change P.card = _
  rw [upper_half _ h,he,hf,if_pos (mem_univ i)]

private noncomputable def fan (D : V → V → Prop) (S : Finset V) (x : V) :=
  ({x} ×ˢ fringe D S x) ∪ (fringe D S x ×ˢ {x})

private lemma split_frame (D : V → V → Prop) (sym : ∀ x y, D x y ↔ D y x)
    {S : Finset V} {x : V} (hx : x ∈ S) :
    frame D S = frame D (S.erase x) ∪ fan D S x ∧
    Disjoint (frame D (S.erase x)) (fan D S x) ∧
    (fan D S x).card = 2*(fringe D S x).card := by
  have eq (y z : V) : (y,z) ∈ frame D S ↔
      (y,z) ∈ frame D (S.erase x) ∨ (y,z) ∈ fan D S x := by
    by_cases a : y = x
    · subst y
      simp [frame,holes,active,fan,fringe,hx,ne_comm (a := z)]
    by_cases b : z = x
    · subst z
      simp [frame,holes,active,fan,fringe,hx,a,Ne.symm a,sym y x]
    simp [frame,holes,active,fan,fringe,a,b,Ne.symm a,Ne.symm b]
  refine ⟨by ext ⟨y,z⟩; rw [mem_union]; exact eq y z,?_,?_⟩
  · apply disjoint_left.mpr
    rintro ⟨y,z⟩ h u
    simp only [fan,mem_union,mem_product,mem_singleton,fringe,mem_filter] at u
    rcases u with ⟨rfl,_,_,nd⟩|⟨⟨_,_,nd⟩,rfl⟩
    · simp [frame,active,holes,nd] at h
    simp [frame,active,holes,sym y z,nd] at h
  have dis : Disjoint ({x} ×ˢ fringe D S x) (fringe D S x ×ˢ {x}) := by
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ u h
    have t : y = x := mem_singleton.mp (mem_product.mp u).1
    exact (mem_filter.mp (mem_product.mp h).1).2.1 t.symm
  rw [fan,card_union_of_disjoint dis,card_product,card_product,card_singleton,one_mul,mul_one,
      two_mul]

private noncomputable def paint (D : V → V → Prop) (S : Finset V) (x : V) (i : Fin k)
    (c : V → V → Fin k) (y z : V) : Fin k :=
  if (y,z) ∈ fan D S x then i else c y z

private lemma tally (D : V → V → Prop) (sym : ∀ x y, D x y ↔ D y x)
    {S : Finset V} {x : V} (hx : x ∈ S) (i j : Fin k) (c : V → V → Fin k) :
    toll (paint D S x i c) (frame D S) j =
      toll c (frame D (S.erase x)) j + 2*(if j=i then (fringe D S x).card else 0) := by
  obtain ⟨eq,dis,sz⟩ := split_frame D sym hx
  let G (p : V × V) := paint D S x i c p.1 p.2 = j
  have old : (frame D (S.erase x)).filter G =
      (frame D (S.erase x)).filter (fun p => c p.1 p.2 = j) := by
    refine filter_congr fun p hp => ?_
    exact by unfold G paint; rw [if_neg (disjoint_left.mp dis hp)]
  have new : (fan D S x).filter G = (fan D S x).filter (fun _ => i = j) := by
    refine filter_congr fun p hp => ?_
    exact by unfold G paint; rw [if_pos hp]
  change ((frame D S).filter G).card = _
  rw [eq,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis),old,new]
  by_cases h : j = i
  · simp [h,sz,toll]
  simp [h,Ne.symm h,toll]

omit [Fintype V] in
private lemma paint_sym (D : V → V → Prop) (S : Finset V) (x : V) (i : Fin k)
    {c : V → V → Fin k} (sc : ∀ y z, c y z = c z y) (y z : V) :
    paint D S x i c y z = paint D S x i c z y := by
  have e : (y,z) ∈ fan D S x ↔ (z,y) ∈ fan D S x := by
    simp only [fan,mem_union,mem_product]
    tauto
  unfold paint
  rw [if_congr e rfl (sc y z)]

private theorem partial_budget (hk : 1 ≤ k) (D : V → V → Prop) (sym : ∀ x y, D x y ↔ D y x)
    (big : (k-1)*(k-2) ≤ (holes D).card) (S : Finset V)
    (w : Fin k → ℕ) (ws : 2*(∑ i, w i) = (frame D S).card) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧ (∀ i, toll c (frame D S) i = 2*w i) ∧
      ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ∃ i : Fin k, ∀ y ∈ T, x ≠ y → ¬ D x y → c x y = i := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · have e : frame D ∅ = holes D := by simp [frame,active]
      rw [e] at ws
      obtain ⟨c,sc,hw⟩ := fill_reserved hk D sym w ws
      refine ⟨c,sc,by rwa [e],?_⟩
      rintro T sub ⟨x,hx⟩
      have vac : x ∈ (∅ : Finset V) := sub hx
      simp at vac
    obtain ⟨x,hx,i,can⟩ := pay_min hk D S ne w ws big
    obtain ⟨eq,dis,sz⟩ := split_frame D sym hx
    have next : 2*(∑ j, Cuts.spend w i (fringe D S x).card j) = (frame D (S.erase x)).card := by
      rw [eq,card_union_of_disjoint dis,sz] at ws
      have := Cuts.spent can
      omega
    obtain ⟨c,sc,hw,peel⟩ := ih _ (erase_ssubset hx) _ next
    refine ⟨paint D S x i c,paint_sym _ _ _ _ sc,?_,?_⟩
    · intro j
      rw [tally D sym hx,hw,← mul_add,Cuts.refund can]
    intro T sub nonempty
    by_cases h : x ∈ T
    · refine ⟨x,h,i,fun y hy xy no => ?_⟩
      exact if_pos (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨sub hy,xy,no⟩⟩))
    have ts : T ⊆ S.erase x := fun y hy => mem_erase.mpr ⟨fun e => h (e ▸ hy),sub hy⟩
    obtain ⟨y,hy,j,v⟩ := peel T ts nonempty
    refine ⟨y,hy,j,fun z hz yz no => ?_⟩
    have old : (y,z) ∈ frame D (S.erase x) :=
      mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ts hy,ts hz⟩,yz,no⟩)
    rw [paint,if_neg (disjoint_left.mp dis old)]
    exact v z hz yz no

/-- The missing pairs are specified in advance. Every distribution has a
realisation in which the undeleted graph admits monochromatic star removal. -/
theorem prescribed_reserve (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (D : Fin n → Fin n → Prop) (sym : ∀ x y, D x y ↔ D y x)
    (big : (k-1)*(k-2) ≤ volume univ (fun x y => x ≠ y ∧ D x y)) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Peels c D := by
  have e : frame D univ = (univ : Finset (Fin n)).offDiag := by
    ext ⟨x,y⟩
    simp only [frame,active,holes,mem_union,mem_filter,mem_product,mem_offDiag,mem_univ]
    tauto
  have total : 2*(∑ i, w i) = (frame D univ).card := by
    rw [e,offDiag_card,card_univ,Fintype.card_fin,ws,mul_comm 2]
    simpa only [Nat.choose_one_right,Nat.mul_sub,mul_one] using Nat.choose_succ_right_eq n 1
  obtain ⟨c,sc,hw,peel⟩ := partial_budget hk D sym (by rwa [hole_count]) univ w total
  refine ⟨c,⟨sc,fun i => ?_⟩,fun T => peel T (subset_univ _)⟩
  have eq : pairs c univ {i} = (frame D univ).filter (fun p => c p.1 p.2 = i) := by
    ext ⟨x,y⟩
    rw [e]
    simp [pairs]
  rw [mass,eq]
  exact hw i

theorem blocks_at_reserve {W : Type*} {G : W → W → Prop} (cycle : Cyclic G)
    (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (D : Fin n → Fin n → Prop) (sym : ∀ x y, D x y ↔ D y x)
    (big : (k-1)*(k-2) ≤ volume univ (fun x y => x ≠ y ∧ D x y)) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ¬ ∃ f : W → Fin n, Function.Injective f ∧ Unique c G f ∧ ∀ x y, G x y → ¬ D (f x) (f y) := by
  obtain ⟨c,hw,p⟩ := prescribed_reserve hk w ws D sym big
  exact ⟨c,hw,p.blocks cycle⟩

end Rainbow.Damage

