import Rainbow.Converse

/-!
The peeling bound is exact for unboundedly many colour counts, already
for the triangle. The elementary Gallai connected-colour lemma below is
included to make the sharpness argument independent of external results.
-/

noncomputable section
namespace Rainbow.Damage
open Finset Routes
open scoped Classical
variable {V C : Type*} {c : V → V → C} {D : V → V → Prop} {k n : ℕ}

def SurvivingTriangle (c : V → V → C) (D : V → V → Prop) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ¬ D x y ∧ ¬ D y z ∧ ¬ D z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

theorem Peels.no_triangle (p : Peels c D) (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, D x y ↔ D y x) : ¬ SurvivingTriangle c D := by
  rintro ⟨x,y,z,xy,yz,zx,a,b,d,f,g,h⟩
  let S : Finset V := {x,y,z}
  have u : x ∈ S := by simp [S]
  have v : y ∈ S := by simp [S]
  have w : z ∈ S := by simp [S]
  obtain ⟨t,ht,i,one⟩ := p S ⟨x,u⟩
  simp only [S,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact h (((sc _ _).trans (one _ w zx.symm (mt (sym _ _).mp d))).trans
      (one _ v xy a).symm)
  · exact f (((sc _ _).trans (one _ u xy.symm (mt (sym _ _).mp a))).trans
      (one _ w yz b).symm)
  exact g (((sc _ _).trans (one _ v yz.symm (mt (sym _ _).mp b))).trans
    (one _ u zx d).symm)

/-- Test constancy along edges of colour i with values in the palette.
The induction uses the row at the new vertex. -/
private def Rigid (c : V → V → C) (S : Finset V) (i : C) : Prop :=
  ∀ t : V → C, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = i → t x = t y) →
    ∀ x ∈ S, ∀ y ∈ S, t x = t y

variable [DecidableEq V] [DecidableEq C]

private lemma extend_mass (sc : ∀ x y, c x y = c y x) {x y : V} {S : Finset V}
    (hx : x ∉ S) (hy : y ∈ S) {i : C} (e : c x y = i) :
    mass c S {i} + 2 ≤ mass c (insert x S) {i} := by
  let T := pairs c S {i}
  have a : x ≠ y := fun k => hx (k.symm ▸ hy)
  have b : (x,y) ∉ T := fun u => hx (mem_pairs.mp u).1
  have d : (y,x) ∉ insert (x,y) T := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun k => a (Prod.mk.inj k).2,fun u => hx (mem_pairs.mp u).2.1⟩
  have sub : insert (y,x) (insert (x,y) T) ⊆ pairs c (insert x S) {i} := by
    rintro ⟨s,t⟩ h
    rcases mem_insert.mp h with e'|w
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
      exact mem_pairs.mpr ⟨mem_insert_of_mem hy,mem_insert_self ..,a.symm,
        mem_singleton.mpr ((sc _ _).trans e)⟩
    rcases mem_insert.mp w with e'|q
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
      exact mem_pairs.mpr ⟨mem_insert_self ..,mem_insert_of_mem hy,a,mem_singleton.mpr e⟩
    obtain ⟨hs,ht,r,l⟩ := mem_pairs.mp q
    exact mem_pairs.mpr ⟨mem_insert_of_mem hs,mem_insert_of_mem ht,r,l⟩
  have m := card_le_card sub
  rw [card_insert_of_not_mem d,card_insert_of_not_mem b] at m
  exact m

private lemma gallai (sc : ∀ x y, c x y = c y x) (zero : C) (S : Finset V)
    (safe : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → z ≠ x →
      c x y ≠ c y z → c y z ≠ c z x → c z x = c x y) :
    ∃ i : C, Rigid c S i ∧ 2*(S.card-1) ≤ mass c S {i} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨zero,by simp [Rigid],by simp⟩
  | @insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨zero,by simp [Rigid],by simp⟩
    have nx (y : V) (hy : y ∈ S) : x ≠ y := fun e => hx (e.symm ▸ hy)
    have sub : S ⊆ insert x S := subset_insert _ _
    obtain ⟨i,h,weight⟩ := ih (fun _ a _ b _ d => safe _ (sub a) _ (sub b) _ (sub d))
    rw [card_insert_of_not_mem hx,Nat.add_sub_cancel]
    by_cases e : ∃ y ∈ S, c x y = i
    · obtain ⟨y,hy,hit⟩ := e
      refine ⟨i,?_,?_⟩
      · intro t same
        have all := h t (fun _ a _ b => same _ (sub a) _ (sub b))
        have to_y (u : V) (hu : u ∈ insert x S) : t u = t y := by
          rcases mem_insert.mp hu with rfl|u'
          · exact same _ (mem_insert_self ..) _ (sub hy) (nx _ hy) hit
          exact all _ u' _ hy
        exact fun _ u _ v => (to_y _ u).trans (to_y _ v).symm
      have := extend_mass sc hx hy hit
      have := card_pos.mpr ne
      omega
    push_neg at e
    have const := h (c x) (by
      intro y hy z hz yz col
      have a : c x y ≠ c y z := fun p => e y hy (p.trans col)
      have b : c y z ≠ c z x := fun p => e z hz ((sc x z).trans (p.symm.trans col))
      exact (safe x (mem_insert_self ..) y (sub hy) z (sub hz) (nx _ hy) yz
        (nx _ hz).symm a b).symm.trans (sc z x))
    obtain ⟨y,hy⟩ := ne
    refine ⟨c x y,?_,?_⟩
    · intro t same
      have to_x (u : V) (hu : u ∈ insert x S) : t x = t u := by
        rcases mem_insert.mp hu with rfl|u'
        · rfl
        exact same _ (mem_insert_self ..) _ (sub u') (nx _ u') (const _ u' _ hy)
      exact fun _ u _ v => (to_x _ u).symm.trans (to_x _ v)
    have h₀ : ({x} : Finset V) ⊆ insert x S := singleton_subset_iff.mpr (mem_insert_self ..)
    have m := across sc h₀ sub (by simp [hx]) {c x y}
    rw [sum_singleton] at m
    apply le_trans _ m
    apply Nat.mul_le_mul_left
    exact card_le_card fun z hz => mem_nbr.mpr ⟨hz,nx _ hz,mem_singleton.mpr (const _ hz _ hy)⟩

def Clears (k n d : ℕ) : Prop :=
  ∀ (w : Fin k → ℕ), (∑ i, w i) = n.choose 2 →
    ∀ D : Fin n → Fin n → Prop, (∀ x y, D x y ↔ D y x) →
      2*d ≤ volume univ (fun x y => x ≠ y ∧ D x y) →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ SurvivingTriangle c D

private lemma twice (m : ℕ) : 2*m.choose 2 = m*(m-1) := by
  rw [mul_comm]
  simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq m 1

theorem clears_all (hk : 1 ≤ k) (n : ℕ) : Clears k n ((k-1).choose 2) := by
  intro w ws D sym big
  rw [twice,show k-1-1 = k-2 by omega] at big
  obtain ⟨c,m,p⟩ := prescribed_reserve hk w ws D sym big
  exact ⟨c,m,p.no_triangle m.1 sym⟩

private lemma outside_count (S : Finset (Fin n)) (D : Fin n → Fin n → Prop)
    (h : ∀ x y, D x y ↔ x ≠ y ∧ ¬ (x ∈ S ∧ y ∈ S)) :
    volume univ (fun x y => x ≠ y ∧ D x y) + 2*S.card.choose 2 = 2*n.choose 2 := by
  let H := (univ ×ˢ univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ D p.1 p.2)
  have eq : H.card = volume univ (fun x y => x ≠ y ∧ D x y) := by
    simp only [H,volume,Book.count,Book.sel,card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split_ifs <;> rfl
  have split : H ∪ S.offDiag = (univ : Finset (Fin n)).offDiag := by
    ext ⟨x,y⟩
    simp only [H,mem_union,mem_offDiag,mem_filter,mem_product,mem_univ,h]
    tauto
  have dis : Disjoint H S.offDiag := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    exact ((h x y).mp (mem_filter.mp a).2.2).2 ⟨(mem_offDiag.mp b).1,(mem_offDiag.mp b).2.1⟩
  have z := card_union_of_disjoint dis
  rw [split,offDiag_card,card_univ,Fintype.card_fin,offDiag_card,eq] at z
  rw [twice,twice,Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
  exact z.symm

/-- The surviving clique is specified before the colouring.
Each quota is one short of the spanning-colour bound. -/
theorem triangle_obstruction (hk : 3 ≤ k) (hn : k ≤ n) (eq : n.choose 2 = k*(k-2)) :
    let w := fun _ : Fin k => k-2
    (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∃ D : Fin n → Fin n → Prop, (∀ x y, D x y ↔ D y x) ∧ (∀ x, ¬ D x x) ∧
      volume univ (fun x y => x ≠ y ∧ D x y) + 2 = 2*(k-1).choose 2 ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → SurvivingTriangle c D ∧ ¬ Peels c D := by
  intro w
  have total : (∑ i, w i) = n.choose 2 := by simp [w,eq]
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa)
  let D (x y : Fin n) := x ≠ y ∧ ¬ (x ∈ S ∧ y ∈ S)
  have sym (x y) : D x y ↔ D y x := by unfold D; rw [ne_comm, and_comm (a := x ∈ S)]
  refine ⟨total,any_budget (by omega) w total,D,sym,fun _ t => t.1 rfl,?_,?_⟩
  · have h := outside_count S D (fun _ _ => Iff.rfl)
    rw [sz,eq,twice] at h
    have e : k*(k-2)+(k-2) = k*(k-1)-2 := by
      have h₁ : k*(k-2)+k = k*(k-1) := by
        calc
          _ = k*((k-2)+1) := by ring
          _ = _ := by rw [show k-2+1 = k-1 by omega]
      omega
    have a : (k-1)*(k-2)+(k-2) = k*(k-2) := by
      rw [← Nat.succ_mul,show (k-1).succ = k by omega]
    rw [twice,show k-1-1 = k-2 by omega]
    omega
  intro c matchc
  suffices res : SurvivingTriangle c D from ⟨res,fun p => p.no_triangle matchc.1 sym res⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨i,_,massive⟩ := gallai matchc.1 ⟨0,by omega⟩ S (by
    intro x hx y hy z hz xy yz zx a b
    by_contra d
    exact no ⟨x,y,z,xy,yz,zx,fun u => u.2 ⟨hx,hy⟩,fun u => u.2 ⟨hy,hz⟩,
      fun u => u.2 ⟨hz,hx⟩,a,b,d⟩)
  have cap : mass c S {i} ≤ 2*(k-2) :=
    (mass_mono (subset_univ S) Subset.rfl).trans (matchc.2 i).le
  omega

theorem triangle_fixed_exact (hk : 3 ≤ k) (hn : k ≤ n) (eq : n.choose 2 = k*(k-2)) :
    IsLeast {d : ℕ | Clears k n d} ((k-1).choose 2) := by
  refine ⟨clears_all (by omega) _,?_⟩
  intro d ok
  by_contra! under
  obtain ⟨total,_,D,sym,_,count,hit⟩ := triangle_obstruction hk hn eq
  obtain ⟨c,m,free⟩ := ok _ total D sym (by omega)
  exact free (hit c m).1

/-- Shifting m=n−1 and p=k−2 makes the recurrence subtraction-free. -/
private lemma pell (bound : ℕ) :
    ∃ m p : ℕ, bound ≤ p+2 ∧ 1 ≤ p ∧ p+2 ≤ m+1 ∧ (m+1)*m = 2*((p+2)*p) := by
  induction bound with
  | zero => exact ⟨2,1,by decide,by decide,by decide,by decide⟩
  | succ bound ih =>
    obtain ⟨m,p,a,b,u,e⟩ := ih
    exact ⟨3*m+4*p+5,2*m+3*p+3,by omega,by omega,by omega,by linarith only [e]⟩

theorem sharp_orders (bound : ℕ) :
    ∃ n k : ℕ, bound ≤ k ∧ 3 ≤ k ∧ k ≤ n ∧ n.choose 2 = k*(k-2) ∧
      IsLeast {d : ℕ | Clears k n d} ((k-1).choose 2) := by
  obtain ⟨m,p,hb,hp,hn,e⟩ := pell bound
  have eq : (m+1).choose 2 = (p+2)*(p+2-2) := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_sub_cancel,e,
      Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨_,_,hb,by omega,hn,eq,triangle_fixed_exact (by omega) hn eq⟩

theorem triangle_reserve_exact (bound : ℕ) :
    ∃ k : ℕ, bound ≤ k ∧ 3 ≤ k ∧ IsLeast {d : ℕ | ∀ n, Clears k n d} ((k-1).choose 2) := by
  obtain ⟨n,k,hb,hk,_,_,best⟩ := sharp_orders bound
  exact ⟨k,hb,hk,clears_all (by omega),fun _ h => best.2 (h n)⟩

end Rainbow.Damage
