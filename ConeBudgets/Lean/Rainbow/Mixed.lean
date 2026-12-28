import Rainbow.OrdersOfJoins

/-! Comparing the three actual least thresholds. -/
noncomputable section
namespace Rainbow.Link
open Finset Filter Routes
open scoped Classical

noncomputable def High {W : Type*} [Fintype W] (G : W → W → Prop) :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal univ G k n} N ∧ d*scale k ≤ N ∧ (N:ℝ) ≤ 801*scale k

/-- The real-variable comparison from Rainbow.Book.Transition. -/
theorem grow_ratio (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*cubeScale k ≤ scale k := by
  have large : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => (k:ℝ)/(Real.log k)^3) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 3).comp large).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    ratio.eventually (eventually_ge_atTop (M^6))] with k hl hm
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = M^6*((cubeScale k)^3)^2 := by ring
    _ ≤ ((k:ℝ)/(Real.log k)^3)*((cubeScale k)^3)^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by rw [cubeScale_pow]; ring

variable {A D : Type*} [Fintype A] [Fintype D]
  {G : A → A → Prop} {J : D → D → Prop} {a : A} {d : D} {m t : ℕ}

/-- The right threshold eventually exceeds any fixed multiple of the left.
The connected threshold is sandwiched within a constant factor of the minimum. -/
noncomputable def Mixed (G : A → A → Prop) (a : A) (J : D → D → Prop) (d : D) (m : ℕ) :=
  Middle G ∧ High J ∧ Middle (Join G a J d m) ∧
  ∃ P : ℕ, 0 < P ∧ ∀ R : ℝ, 0 ≤ R → ∀ᶠ k : ℕ in atTop, ∃ x y N : ℕ,
    IsLeast {n | Graph.Universal univ G k n} x ∧
    IsLeast {n | Graph.Universal univ J k n} y ∧
    IsLeast {n | Graph.Universal univ (Join G a J d m) k n} N ∧
    R*x < y ∧ N ≤ min x y ∧ min x y < P*N

theorem compare (low : Budgeted (Join G a J d m) t) (u : Middle G) (v : High J) :
    Mixed G a J d m := by
  refine ⟨u,v,order_of_budget low (.inl u),?_⟩
  obtain ⟨P,hp,bd⟩ := minimum_bound low (.inl u)
  obtain ⟨_,_,e⟩ := u
  obtain ⟨δ,hd,j⟩ := v
  refine ⟨12289*P,by positivity,?_⟩
  intro R hR
  filter_upwards [e,j,bd,grow_ratio ((R*12289+1)/δ),eventually_ge_atTop 1] with k l r b hr hk
  obtain ⟨x,hx,_,cx⟩ := l
  obtain ⟨y,hy,cy,_⟩ := r
  obtain ⟨N,hn,_,_,z⟩ := b
  refine ⟨x,y,N,hx,hy,hn,?_,z x y hx hy⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hr
  have pos : 0 < cubeScale k := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (by omega : 0 < k)) _
  linarith only [mul_le_mul_of_nonneg_left cx hR,cy,hr,pos]

variable {E A' D' E' : Type*} [Fintype E] [Fintype A'] [Fintype D'] [Fintype E']

theorem mixed_sub (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ)
    (u : Middle (Routes.Sub l r)) (v : High (Routes.Sub l' r')) :
    Mixed (Routes.Sub l r) (base D E a) (Routes.Sub l' r') (base D' E' a') m :=
  compare (flexible l r a l' r' a' m 0 (fun _ => rfl)) u v

omit [Fintype A] [Fintype D] [Fintype E] in
theorem simple_sub (l : E → A) (r : E → D) :
    (∀ x y, Routes.Sub l r x y → Routes.Sub l r y x) ∧ ∀ x, ¬ Routes.Sub l r x x := by
  constructor
  · rintro (i|i) (j|j) h <;> exact h
  rintro (i|i) <;> exact id

/-- A cyclic pseudoforest at the second end, with its own original root. -/
theorem mixed_sparse (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ)
    [DecidableRel (Routes.Sub l' r')]
    (u : Middle (Routes.Sub l r))
    (s : Graph.Sparse (Routes.Sub l' r') univ) (cy : Graph.HasCycle (Routes.Sub l' r') univ) :
    Mixed (Routes.Sub l r) (base D E a) (Routes.Sub l' r') (base D' E' a') m :=
  mixed_sub l r a l' r' a' m u
    (Graph.threshold (simple_sub l' r').1 (simple_sub l' r').2 s cy)

noncomputable abbrev pole (t : ℕ) : Fin t → Unit := fun _ => ()
noncomputable abbrev Bip (t : ℕ) := Routes.Sub (pole t) (pole t)
noncomputable abbrev anchor (t : ℕ) := base Unit (Fin t) ()

theorem four_cycle : High (Bip 2) := by
  let X := (univ : Finset ((Unit ⊕ Unit) ⊕ Fin 2))
  let x : (Unit ⊕ Unit) ⊕ Fin 2 := .inl (.inl ())
  let y : (Unit ⊕ Unit) ⊕ Fin 2 := .inl (.inr ())
  let u : (Unit ⊕ Unit) ⊕ Fin 2 := .inr 0
  let v : (Unit ⊕ Unit) ⊕ Fin 2 := .inr 1
  have two (z) : (X.filter (Bip 2 z)).card = 2 := by
    rcases z with (⟨⟩|⟨⟩)|i
    · have eq : X.filter (Bip 2 (.inl (.inl ()))) = {u,v} := by
        ext z; rcases z with (j|j)|k <;> simp [X,u,v,Bip,Routes.Sub,Adj,pole]
        omega
      rw [eq]; simp [u,v]
    · have eq : X.filter (Bip 2 (.inl (.inr ()))) = {u,v} := by
        ext z; rcases z with (j|j)|k <;> simp [X,u,v,Bip,Routes.Sub,Adj,pole]
        omega
      rw [eq]; simp [u,v]
    have eq : X.filter (Bip 2 (.inr i)) = {x,y} := by
      ext z; rcases z with (j|j)|k <;> simp [X,x,y,Bip,Routes.Sub,Adj,pole]
    rw [eq]; simp [x,y]
  have s : Graph.Sparse (Bip 2) X := by
    intro T sub
    calc
      _ ≤ ∑ _i ∈ T, 2 := sum_le_sum fun i _ =>
        (card_le_card (filter_subset_filter _ sub)).trans (two i).le
      _ = _ := by simp [mul_comm]
  obtain ⟨sym,no⟩ := simple_sub (pole 2) (pole 2)
  exact Graph.threshold sym no s (Graph.find_cycle no ⟨x,mem_univ _⟩ (fun i _ => (two i).ge))

/-- Two non-adjacent poles and t two-edge paths at the left,
a four-cycle at the right, and any positive connecting length. -/
theorem example_family (t m : ℕ) (ht : 4 ≤ t) :
    Mixed (Bip t) (anchor t) (Bip 2) (anchor 2) m := by
  apply mixed_sub _ _ _ _ _ _ m _ four_cycle
  exact many_edges _ _ (by simp) (by simpa)

end Rainbow.Link
