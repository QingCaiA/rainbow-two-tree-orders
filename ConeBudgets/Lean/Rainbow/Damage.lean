import Rainbow.CrossTrail

/-! Work in the original colouring. Lost edges count once in each direction. -/
noncomputable section
namespace Rainbow.Damage
open Finset Routes Link Book
open scoped Classical
variable {V C : Type} {W : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T : Finset V} {B F : Finset C} {Z : V → V → Prop}
  {b A p q : ℕ} {G : W → W → Prop}

def load (S : Finset V) (Z : V → V → Prop) :=
  volume S (fun x y => x ≠ y ∧ Z x y)

def hit (c : V → V → C) (S : Finset V) (F : Finset C) (Z : V → V → Prop)
    (G : W → W → Prop) :=
  ∃ f : W → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ Unique c G f ∧ Avoid c G f F ∧
    ∀ i j, G i j → ¬ Z (f i) (f j)

def spoil (c : V → V → C) (F : Finset C) (Z : V → V → Prop) (x y : V) :=
  Z x y ∨ c x y ∈ F

theorem combined_cost (c : V → V → C) (S : Finset V) (F : Finset C) (Z : V → V → Prop) :
    load S (spoil c F Z) ≤ load S Z + mass c S F := by
  rw [mass_rows,load,load,volume,volume,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨sy,ne,h|h⟩ := mem_sel.mp hy
  · exact mem_union_left _ (mem_sel.mpr ⟨sy,ne,h⟩)
  exact mem_union_right _ (mem_nbr.mpr ⟨sy,ne,h⟩)

omit [DecidableEq V] [DecidableEq C] in
theorem recover (h : Protected (masked c (spoil c F Z)) S {none} G) :
    hit c S F Z G := by
  obtain ⟨f,inj,hf,good,clean⟩ := h
  have safe (i j) (e : G i j) : ¬ spoil c F Z (f i) (f j) :=
    fun d => clean i j e (by simp [masked,d])
  refine ⟨f,inj,hf,?_,fun i j e h => safe i j e (.inr h),fun i j e h => safe i j e (.inl h)⟩
  intro x y xy u v uv eq
  exact good x y xy u v uv (by simp only [masked,if_neg (safe x y xy),if_neg (safe u v uv),eq])

/-- Masking turns an arbitrarily distributed fault set into a single
exceptional colour. The estimates from Holes are sharpened to ignore loops. -/
lemma mask_control (H : Caps c S B b A) (sym : ∀ x y, Z x y ↔ Z y x)
    (cost : load S Z ≤ 2*b^2) :
    Caps (masked c Z) S (B.image some) b (b^2) ∧
    Routes.Exception (masked c Z) S b A {none} ∧
    mass c S B ≤ mass (masked c Z) S (B.image some) + load S Z := by
  have normal (i : C) : mass (masked c Z) S {some i} ≤ mass c S {i} := by
    apply card_le_card
    rintro ⟨x,y⟩ e
    obtain ⟨u,v,ne,col⟩ := mem_pairs.mp e
    by_cases h : Z x y
    · simp [masked,h] at col
    exact mem_pairs.mpr ⟨u,v,ne,by simpa [masked,h] using col⟩
  have void : mass (masked c Z) S {none} ≤ 2*b^2 := by
    rw [mass_rows]
    apply le_trans _ cost
    refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
    obtain ⟨v,d,k⟩ := mem_nbr.mp hy
    exact mem_sel.mpr ⟨v,d,by by_contra h; simp [masked,h] at k⟩
  refine ⟨⟨?_,H.pos,le_rfl,?_,?_⟩,⟨void,?_⟩,?_⟩
  · intro x y
    unfold masked
    simp only [sym x y,H.sym x y]
  · rintro (_|i)
    · exact void
    exact (normal i).trans ((H.all i).trans (Nat.mul_le_mul_left _ H.sq))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (normal j).trans (H.small j hj)
  · rintro (_|i) hi
    · exact (hi (mem_singleton_self _)).elim
    exact (normal i).trans (H.all i)
  rw [mass_rows,mass_rows,load,volume,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨v,ne,k⟩ := mem_nbr.mp hy
  by_cases h : Z x y
  · exact mem_union_right _ (mem_sel.mpr ⟨v,ne,h⟩)
  exact mem_union_left _ (mem_nbr.mpr ⟨v,ne,by rw [masked,if_neg h]; exact mem_image_of_mem _ k⟩)

variable [Fintype C]

theorem survive_grid (rule : FromGrid G p q) (H : Caps c S B b A)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : 4*p ≤ b) (few : price q p p ≤ b) (fit : price q p p*S.card ≤ b^2)
    (sym : ∀ x y, Z x y ↔ Z y x)
    (loss : 2*load S (spoil c F Z) ≤ b^2)
    (excess : factor q*b^2 + load S (spoil c F Z) < mass c S B) :
    hit c S F Z G := by
  let D := spoil c F Z
  have sd : ∀ x y, D x y ↔ D y x := by
    intro x y
    simp only [D,spoil,sym x y,H.sym x y]
  obtain ⟨h,g,pay⟩ := mask_control H sd (by unfold D; omega)
  obtain ⟨L⟩ := local_lists (masked c D) S q
  have pay' : factor q*b^2 < mass (masked c D) S (B.image some) := by
    have e : factor q*b^2 + load S D < mass c S B := excess
    omega
  obtain ⟨I,i,hi,J,j,hj,dis,grid⟩ := exceptional_block h g L (fun _ w => pair_ne w rfl)
    cap size room big few fit pay' loss
  apply recover
  apply rule h.sym
  refine ⟨I,i,hi,J,j,hj,dis,?_⟩
  intro x hx y hy
  obtain ⟨pair,k⟩ := grid x hx y hy
  have ok : ¬ D y x := fun d => k ⟨pair_ne pair,d⟩
  exact ⟨pair,by simp [masked,ok]⟩

end Rainbow.Damage
