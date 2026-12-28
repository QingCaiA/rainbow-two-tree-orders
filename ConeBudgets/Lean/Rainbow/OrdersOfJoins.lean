import Rainbow.Certificates

/-! From a single forcing order to the least eventual threshold.
The right endpoint need have no known upper bound. -/
noncomputable section
namespace Rainbow.Link
open Finset Filter Routes
open scoped Classical
variable {A D : Type*} [Fintype A] [Fintype D] {m t : ℕ} {G : A → A → Prop}
  {J : D → D → Prop} {a : A} {d : D}

theorem lower (low : Budgeted G t) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Graph.Universal univ G k N →
      cubeScale k / P < N := by
  obtain ⟨P,hp,x⟩ := low
  refine ⟨P,hp,?_⟩
  filter_upwards [x] with k y
  intro N good
  have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (by positivity)).mp
  by_contra! le
  obtain ⟨b,w,_,_,_,ws,_,hit⟩ := y
  obtain ⟨c,sc,ms,no⟩ := good _ le w ws
  exact no (copy (hit c ⟨sc,ms⟩ ∅ ∅ (by simp) (by simp)))

theorem order_of_budget (low : Budgeted (Join G a J d m) t)
    (up : Middle G ∨ Middle J) : Middle (Join G a J d m) := by
  have avail : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, Graph.Universal univ (Join G a J d m) k N ∧
      (N:ℝ) ≤ 12289*cubeScale k := by
    rcases up with ⟨_,_,L⟩|⟨_,_,R⟩
    · filter_upwards [L] with k u
      obtain ⟨N,h,_,b⟩ := u
      exact ⟨N,upper (.inl h.1),b⟩
    filter_upwards [R] with k u
    obtain ⟨N,h,_,b⟩ := u
    exact ⟨N,upper (.inr h.1),b⟩
  obtain ⟨P,hp,lo⟩ := lower low
  refine ⟨P,hp,?_⟩
  filter_upwards [avail,lo] with k high base
  obtain ⟨N,v,w⟩ := high
  have ex : ∃ n, Graph.Universal univ (Join G a J d m) k n := ⟨N,v⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,base _ (Nat.find_spec ex),
    (Nat.cast_le.mpr (Nat.find_min' ex v)).trans w⟩

theorem transmission (L : Certified G a) (R : Certified J d) (len : m ≠ 1)
    (up : Middle G ∨ Middle J) : Middle (Join G a J d m) :=
  order_of_budget (quota L R m 0 len (fun _ => rfl)) up

/-- A comparison with the actual two least thresholds, even when they vary irregularly. -/
theorem minimum_bound (low : Budgeted (Join G a J d m) t)
    (up : Middle G ∨ Middle J) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal univ (Join G a J d m) k n} N ∧
      cubeScale k / P < N ∧ (N:ℝ) ≤ 12289*cubeScale k ∧
      ∀ x y : ℕ, IsLeast {n | Graph.Universal univ G k n} x →
        IsLeast {n | Graph.Universal univ J k n} y →
        N ≤ min x y ∧ min x y < 12289*P*N := by
  obtain ⟨P,hp,e⟩ := order_of_budget low up
  have bound : ∀ᶠ k : ℕ in atTop, ∀ x y : ℕ, IsLeast {n | Graph.Universal univ G k n} x →
      IsLeast {n | Graph.Universal univ J k n} y → ((min x y : ℕ):ℝ) ≤ 12289*cubeScale k := by
    rcases up with ⟨_,_,L⟩|⟨_,_,R⟩
    · filter_upwards [L] with k u
      obtain ⟨n,hn,_,b⟩ := u
      intro x y hx _
      exact (Nat.cast_le.mpr ((min_le_left x y).trans (hx.2 hn.1))).trans b
    filter_upwards [R] with k u
    obtain ⟨n,hn,_,b⟩ := u
    intro x y _ hy
    exact (Nat.cast_le.mpr ((min_le_right x y).trans (hy.2 hn.1))).trans b
  refine ⟨P,hp,?_⟩
  filter_upwards [e,bound] with k u z
  obtain ⟨N,least,l,r⟩ := u
  refine ⟨N,least,l,r,?_⟩
  intro x y hx hy
  refine ⟨le_min (least.2 (upper (.inl hx.1))) (least.2 (upper (.inr hy.1))),?_⟩
  have lt := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < P)).mp l
  have w : ((min x y : ℕ):ℝ) < 12289*(P:ℝ)*N := by linarith only [lt,z x y hx hy]
  exact_mod_cast w

variable {E A' D' E' : Type*}
  [Fintype E] [Fintype A'] [Fintype D'] [Fintype E']

noncomputable abbrev Splice (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ) :=
  Join (Routes.Sub l r) (base D E a) (Routes.Sub l' r') (base D' E' a') m

theorem flexible (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m t : ℕ)
    (direct : m = 0 → t = 0) : Budgeted (Splice l r a l' r' a' m) t := by
  by_cases e : m = 1
  · subst m
    let h := budget ((A ⊕ D) ⊕ E) 1 t
    let q := cost A D E + cost A' D' E' + 2*h
    let u := Fintype.card A + Fintype.card D' + h
    let v := Fintype.card D + Fintype.card A' + h
    apply promote (bill q u v)
    intro n k b M c S B F H cap size room big excess few
    obtain ⟨I,si,hi,J,sj,hj,dis,g⟩ := rectangle H cap size room big excess
    refine across_pair H si sj dis l r a l' r' a' (h := h) ?_ ?_ ?_ ?_ ?_ ?_ g few le_rfl
    all_goals unfold u at hi; unfold v at hj; omega
  exact quota (certified_sub l r a) (certified_sub l' r' a') m t e direct

theorem splice_order (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ)
    (up : Middle (Routes.Sub l r) ∨ Middle (Routes.Sub l' r')) :
    Middle (Splice l r a l' r' a' m) :=
  order_of_budget (flexible l r a l' r' a' m 0 (fun _ => rfl)) up

theorem local_density (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ)
    {U : Finset (A ⊕ D)} (pos : U.Nonempty) (I : Finset E)
    (inside : ∀ i ∈ I, Sum.inl (l i) ∈ U ∧ Sum.inr (r i) ∈ U)
    (busy : 2*U.card ≤ I.card) : Middle (Splice l r a l' r' a' m) :=
  splice_order l r a l' r' a' m (.inl (middle l r pos I inside busy))

end Rainbow.Link
