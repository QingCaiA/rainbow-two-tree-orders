import Rainbow.Damage

/-! Pay either for all damaged edges of a row, or for its removal.
Row decisions can be made after the entire colouring is known. -/
noncomputable section
namespace Rainbow.Damage
open Finset Routes Link Book
open scoped Classical
variable {V C : Type} {W : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T : Finset V} {B F : Finset C} {Z : V → V → Prop}
  {b A p q : ℕ} {G : W → W → Prop}

def degreeLoss (S : Finset V) (Z : V → V → Prop) (x : V) :=
  count S (fun y => x ≠ y ∧ Z x y)

def chargeRows (c : V → V → C) (S : Finset V) (B : Finset C) (Z : V → V → Prop) :=
  ∑ x ∈ S, min (degreeLoss S Z x) (2*(nbr c S B x).card)

omit [DecidableEq V] [DecidableEq C] in
theorem by_degree {d : ℕ} (localBound : ∀ x ∈ S, degreeLoss S Z x ≤ d) :
    load S Z ≤ S.card*d := times _ _ localBound

theorem by_total (c : V → V → C) (S : Finset V) (B : Finset C) (Z : V → V → Prop) :
    chargeRows c S B Z ≤ load S Z := sum_le_sum fun _ _ => min_le_left ..

/-- The residual small-colour mass pays for damage in the retained set. -/
theorem trim (sym : ∀ x y, c x y = c y x) (S : Finset V) (B : Finset C) (Z : V → V → Prop) :
    ∃ T ⊆ S, load T Z ≤ chargeRows c S B Z ∧
      mass c S B + load T Z ≤ mass c T B + chargeRows c S B Z := by
  let f := degreeLoss S Z
  let g := fun x => 2*(nbr c S B x).card
  let T := sel S (fun x => f x ≤ g x)
  have sub : T ⊆ S := fun _ e => (mem_sel.mp e).1
  have paid : (∑ x ∈ T, f x) + (∑ x ∈ S \ T, g x) = chargeRows c S B Z := by
    unfold chargeRows
    rw [← sum_sdiff sub,add_comm (∑ x ∈ T, f x)]
    refine congrArg₂ Nat.add ?_ (sum_congr rfl fun x hx => (min_eq_left (show f x ≤ g x from (mem_sel.mp hx).2)).symm)
    apply sum_congr rfl
    intro x hx
    have a : g x ≤ f x := le_of_not_ge (fun h => (mem_sdiff.mp hx).2
      (mem_sel.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
    exact (min_eq_right a).symm
  have le : load T Z ≤ ∑ x ∈ T, f x := by
    apply sum_le_sum
    intro x _
    exact card_le_card fun _ e => mem_sel.mpr ⟨sub (mem_sel.mp e).1,(mem_sel.mp e).2⟩
  have old := mass_drop sym B sub
  have eq : (∑ x ∈ S \ T, g x) = 2*∑ x ∈ S \ T, (nbr c S B x).card := by
    rw [mul_sum]
  exact ⟨T,sub,by omega,by omega⟩

/-- Vertices with little useful mass can suffer large concentrated damage. -/
theorem local_transfer [Fintype C] (rule : FromGrid G p q) (H : Caps c S B b A)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (big : 4*p ≤ b) (few : price q p p ≤ b) (fit : price q p p*S.card ≤ b^2)
    (sym : ∀ x y, Z x y ↔ Z y x)
    (loss : 2*chargeRows c S B (spoil c F Z) ≤ b^2)
    (excess : factor q*b^2 + chargeRows c S B (spoil c F Z) < mass c S B) :
    hit c S F Z G := by
  obtain ⟨T,sub,paid,remain⟩ := trim H.sym S B (spoil c F Z)
  have le := card_le_card sub
  obtain ⟨f,i,s,u,a,d⟩ := survive_grid (F := F) rule (H.sub sub Subset.rfl)
    (le.trans cap) ((Nat.mul_le_mul_left _ le).trans size) ((Nat.pow_le_pow_left le _).trans room)
    big few ((Nat.mul_le_mul_left _ le).trans fit) sym (by omega) (by omega)
  exact ⟨f,i,fun x => sub (s x),u,a,d⟩

end Rainbow.Damage
