import Rainbow.Layers
/- Adapted from R58 Mosaic/Payment. The right side has 2*r positions,
independent of the number h of left vertices. -/
open Finset
namespace Rainbow.Skew
open Cuts Book
open Canopy (Tile Layers mosaic mosaic_sym fee account)
set_option linter.unusedSectionVars false
variable {k h g r : ℕ}
abbrev Slot (h r : ℕ) := Fin h ⊕ (Fin r × Bool)

lemma slot_size (h r : ℕ) : Fintype.card (Slot h r) = (h+2*r) := by
  simp [Slot,mul_comm]

noncomputable def fixed (h r : ℕ) := edges h + edges (2*r) + r*h

lemma whole (h r : ℕ) : edges ((h+2*r)) = fixed h r + r*h := by
  rw [cross]
  unfold fixed
  ring

noncomputable def extra : Slot h r → ℕ :=
  Sum.elim (fun x => price (fun z : Fin h => z) x + r) (fun _ => 0)

lemma split_fixed (h r : ℕ) :
    fixed h r = edges (2*r) + ∑ x : Slot h r, extra x := by
  simp only [extra,Slot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
    total_price,Fintype.card_fin,sum_const,card_univ,smul_eq_mul,sum_const_zero]
  unfold fixed
  ring

lemma extra_le (x : Slot h r) : extra x ≤ (h+2*r) := by
  rcases x with x|x
  · have a := star_price x
    have b : (univ.filter fun y => x < y).card ≤ h :=
      (card_filter_le _ _).trans (by simp)
    change price (fun z : Fin h => z) x + r ≤ _
    omega
  exact Nat.zero_le _

private lemma block (P : Slot h r → Fin k) (m : Fin k) (f : Fin r → Fin h → Fin k)
    (two : ∀ y, ∃ i j, ∀ x, f y x = i ∨ f y x = j) :
    ∃ c : Slot h r → Slot h r → Fin k, (∀ x y, c x y = c y x) ∧ Nonempty (Tile c m P) ∧
      ∀ j, mass c univ {j} = 2*((if m = j then edges (2*r) else 0) +
        bill univ extra P j + ∑ y, ∑ x, if f y x = j then 1 else 0) := by
  choose l rr hr using two
  let d (y : Fin r × Bool) := if y.2 then l y.1 else rr y.1
  let p (x : Fin h) := P (.inl x)
  let a (x : Fin h) (y : Fin r × Bool) :=
    if (f y.1 x = l y.1 ↔ y.2 = true) then f y.1 x else p x
  have prop (x y) : a x y = p x ∨ a x y = d y := by
    rcases y with ⟨y,_|_⟩ <;> by_cases e : f y x = l y
    · simp [a,e]
    · right; simpa [a,d,e] using (hr y x).resolve_left e
    · simp [a,d,e]
    · simp [a,e]
  let v := fun y : Fin r × Bool => y
  let q := fun _ : Fin r × Bool => m
  letI : LinearOrder (Fin r × Bool) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let c := paint p v q a
  refine ⟨c,paint_sym _ _ _ _,⟨Sum.elim (fun _ => False) (fun _ => True),
    Sum.elim p d,?_,?_,?_⟩,?_⟩
  · rintro (x|x) (y|y) u v <;> first | exact u.elim | exact v.elim | rfl
  · rintro (x|x) (y|y) u v <;> first | exact (u trivial).elim | exact v.elim | exact prop _ _
  · rintro (x|x) (y|y) u v
    · exact (min_choice x y).imp (congrArg p) (congrArg p)
    · exact (v trivial).elim
    · exact (u trivial).elim
    exact (u trivial).elim
  intro j
  have eq : mass c univ {j} =
      2*bill univ (price (fun x : Fin h => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if a x y = j then 1 else 0) := by
    convert paint_mass p v q a j using 1
    unfold mass pairs c
    congr 1
    ext e
    simp
  have pair (x y) : (∑ b : Bool, if a x (y,b) = j then 1 else 0) =
      (if f y x = j then 1 else 0) + (if p x = j then 1 else 0) := by
    rw [Fintype.sum_bool]
    by_cases e : f y x = l y
    · simp [a,e,add_comm]
    simp [a,e,Fintype.sum_bool,add_comm]
  have aeq : (∑ x, ∑ y, if a x y = j then 1 else 0) =
      (∑ y, ∑ x, if f y x = j then 1 else 0) + ∑ x, (if p x = j then r else 0) := by
    simp_rw [Fintype.sum_prod_type,pair,sum_add_distrib]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j <;> simp [e]
  have pb : bill univ extra P j = bill univ (price (fun x : Fin h => x)) p j +
      ∑ x, if p x = j then r else 0 := by
    simp only [bill,extra,Slot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      ite_self,sum_const_zero,add_zero]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j <;> simp [← show p x = P (.inl x) from rfl,e]
  have qb : bill univ (price v) q j = if m = j then edges (2*r) else 0 := by
    by_cases e : m = j <;> simp [bill,q,e,total_price,mul_comm]
  rw [eq,pb,qb,aeq]
  ring

theorem layout (hk : 1 ≤ k) (hh : 1 ≤ h) (enough : k ≤ g*r)
    (p : Fin g × Slot h r → Fin k) (m : Fin g → Fin k) (w : Money k) (total : (∑ i,w i) = g*(r*h)) :
    ∃ c : Fin g → Slot h r → Slot h r → Fin k,
      (∀ i x y, c i x y = c i y x) ∧ (∀ i, Nonempty (Tile (c i) (m i) (fun x => p (i,x)))) ∧
      ∀ j, (∑ i, mass (c i) univ {j}) =
        2*(bill univ (fun _ => edges (2*r)) m j + bill univ (fun x => extra x.2) p j + w j) := by
  obtain ⟨f,bills,shape⟩ := Rectangle.fill hk (A := (univ : Finset (Fin g × Fin r)))
    (B := (univ : Finset (Fin h))) (w := w) (by simpa) (by simp [total,mul_assoc])
    ((card_le_card (subset_univ _)).trans (by simpa))
  have ex (i : Fin g) := block (fun x => p (i,x)) (m i) (fun y x => f (i,y) x) fun y => by
    obtain ⟨u,v,e⟩ := shape (i,y) (mem_univ _)
    exact ⟨u,v,fun x => e x (mem_univ _)⟩
  choose c cs tile val using ex
  refine ⟨c,cs,tile,fun j => ?_⟩
  rw [← bills j,Fintype.sum_prod_type]
  simp_rw [val,card_filter]
  simp only [← mul_sum,sum_add_distrib]
  unfold bill
  rw [Fintype.sum_prod_type]


variable {X : Type*} [Fintype X] [DecidableEq X]
omit [DecidableEq X] in
private lemma total_fee (g : ℕ) :
    (∑ x : Fin g × X, fee x) = edges g * Fintype.card X * Fintype.card X := by
  have part (i : Fin g) (x : X) : fee (i,x) =
      price (fun z : Fin g => z) i * Fintype.card X := by
    rw [star_price,fee,card_filter,Fintype.sum_prod_type,card_filter,sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases a : i < j <;> simp [a]
  rw [Fintype.sum_prod_type]
  simp_rw [part,sum_const,card_univ,smul_eq_mul]
  rw [← mul_sum,← sum_mul,total_price,Fintype.card_fin]
  ring

private lemma suffix (Z : Finset (Fin g × X)) :
    Z.card * Z.card ≤ 2*(∑ x ∈ Z, fee x) + Z.card * Fintype.card X := by
  let r (x y : Fin g × X) := x.1 < y.1
  have one (x : Fin g × X) (_ : x ∈ Z) :
      Z.card ≤ count Z (r x) + count Z (fun y => r y x) + Fintype.card X := by
    have a : (univ.image (fun z : X => (x.1,z))).card ≤ Fintype.card X :=
      card_image_le.trans (by simp)
    apply le_trans _ (Nat.add_le_add (card_union_le _ _) a)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    rintro ⟨i,y⟩ hy
    rcases lt_trichotomy x.1 i with l|e|l
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨hy,l⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_univ _,by rw [e]⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨hy,l⟩))
  have ub (x) (_ : x ∈ Z) : count Z (r x) ≤ fee x :=
    card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_sel.mp hy).2⟩
  have a := below Z _ one
  rw [sum_add_distrib,sum_add_distrib,← swap_count Z Z r,sum_const,smul_eq_mul] at a
  linarith only [a,sum_le_sum ub]

private lemma outside {K M : ℕ} (hk : 1 ≤ k) (d : X → ℕ) (cap : ∀ x, d x ≤ K) (h : Fintype.card X ≤ K) (b : k ≤ K)
    (cash : (8*K)*K ≤ M) (w : Money k)
    (sum : (∑ j,w j) = (∑ x : Fin g × X, (fee x+d x.2))+M) :
    ∃ (p : Fin g × X → Fin k) (u : Money k), (∑ j,u j) = M ∧
      ∀ i, w i = bill univ (fun x => fee x+d x.2) p i + u i := by
  let e := Fintype.equivFin X
  let key (x : Fin g × X) := x.1.val*Fintype.card X + (e x.2).val
  have lt {x y : Fin g × X} (a : x.1 < y.1) : key x < key y := by
    have u := Nat.mul_le_mul_right (Fintype.card X) (show x.1.val+1 ≤ y.1.val from a)
    rw [Nat.succ_mul] at u
    dsimp [key]
    omega
  have inj : Function.Injective key := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (ne_of_lt (lt (x := (i,x)) (y := (j,y)) l) eq).elim
    · dsimp [key] at eq
      exact Prod.ext rfl (e.injective (Fin.ext (Nat.add_left_cancel eq)))
    exact (ne_of_lt (lt (x := (j,y)) (y := (i,x)) l) eq.symm).elim
  letI : LinearOrder (Fin g × X) := LinearOrder.lift' key inj
  apply pay hk (fun x => fee x+d x.2) w univ (by simp) sum
  intro Z up x hx
  have bound : fee x ≤ Z.card := card_le_card
    fun y hy => up x hx y (lt (mem_filter.mp hy).2)
  have mx := Nat.mul_le_mul b (Nat.add_le_add bound (cap x.2))
  rw [sum_add_distrib]
  by_cases sm : Z.card ≤ 4*K
  · linarith only [mx,Nat.mul_le_mul_left K sm,cash,Nat.zero_le (K*K),
      Nat.zero_le (∑ y ∈ Z, fee y),Nat.zero_le (∑ y ∈ Z, d y.2)]
  have h' := suffix Z
  have z := Nat.mul_le_mul_left Z.card h
  have y := Nat.mul_le_mul_right Z.card (le_of_not_ge sm)
  linarith only [h',z,y,mx,cash,Nat.zero_le (Z.card*K),Nat.zero_le (K*K),Nat.zero_le (∑ y ∈ Z, d y.2)]

abbrev Space (g h r : ℕ) := Fin g × Slot h r

lemma space_size (g h r : ℕ) : Fintype.card (Space g h r) = g*((h+2*r)) := by
  rw [Fintype.card_prod,Fintype.card_fin,slot_size]

private lemma bill_total :
    edges (Fintype.card (Space g h r)) = (∑ _i : Fin g, edges (2*r)) +
      ((∑ x : Space g h r, (fee x + extra x.2)) + g*(r*h)) := by
  rw [space_size,sum_add_distrib,total_fee,slot_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  linarith only [twice (g*((h+2*r))),congrArg (fun z => z*((h+2*r))*((h+2*r))) (twice g),
    congrArg (fun z => g*z) (twice ((h+2*r))),congrArg (fun z => g*z) (whole h r),congrArg (fun z => g*z) (split_fixed h r)]


theorem fixedMark (hk : 1 ≤ k) (hr : r ≤ k) (enough : 128*k ≤ g*r)
    (w : Money k) (sum : (∑ i,w i) = edges (Fintype.card (Space g k r)))
    (j : Fin k) (large : g * edges (2*r) ≤ w j) :
    ∃ c : Space g k r → Space g k r → Fin k, (∀ x y, c x y = c y x) ∧
    (∀ i, mass c univ {i} = 2*w i) ∧
    ∃ l : Layers c univ, ∀ z, l.mark z = j := by
  let v := spend w j (g*edges (2*r))
  rw [bill_total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have sub : (∑ i,v i) =
      (∑ x : Space g k r, (fee x + extra x.2)) + g*(r*k) := by
    have m := spent large
    unfold v
    omega
  have cash : 8*(3*k)*(3*k) ≤ g*(r*k) := by
    linarith only [Nat.mul_le_mul_right k enough,Nat.zero_le (k*k)]
  obtain ⟨p,u,su,b⟩ := outside hk (X := Slot k r) (K := 3*k)
    extra (fun x => (extra_le x).trans (by omega)) (by rw [slot_size];omega)
    (by omega) cash v sub
  obtain ⟨c,sc,sh,eq⟩ := layout hk hk (by omega : k ≤ g*r) p (fun _ => j) u su
  let tile (i) := Classical.choice (sh i)
  refine ⟨mosaic p c,mosaic_sym p sc,?_,⟨fun x => x.1.val,p,fun _ => j,
    (fun x => (tile x.1).right x.2),(fun x => (tile x.1).ink x.2),?_,?_⟩,fun _ => rfl⟩
  · intro i
    have ac := account p c i
    rw [eq] at ac
    have separate : bill univ (fun x => fee x+extra x.2) p i =
        bill univ fee p i + bill univ (fun x => extra x.2) p i := by
      unfold bill
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split <;> simp
    have a := b i
    rw [separate] at a
    have fixedCost : bill univ (fun _ : Fin g => edges (2*r)) (fun _ => j) i =
        if j = i then g*edges (2*r) else 0 := by
      by_cases e : j = i <;> simp [bill,e]
    rw [fixedCost] at ac
    have pay := refund large i
    unfold v at a
    have tot : w i = bill univ fee p i + bill univ (fun x => extra x.2) p i + u i +
        (if j=i then g*edges (2*r) else 0) := by
      rw [← a,← pay]
      by_cases e : j=i
      · simp [e]
      simp [e,Ne.symm e]
    rw [tot]
    convert ac using 1
    · unfold mass pairs
      congr 1
      ext e
      simp
    ring
  · intro x _ y _ h
    exact if_pos (show x.1 < y.1 from h)
  rintro ⟨i,x⟩ _ ⟨a,y⟩ _ e
  obtain rfl : i = a := Fin.ext e
  simpa [mosaic] using And.intro ((tile i).rr x y)
    (And.intro ((tile i).lr x y) ((tile i).ll x y))

end Rainbow.Skew
