import Rainbow.BookB2
import Rainbow.TestB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {p q : ℕ}

def TwoLaw (G : W → W → Prop) :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ m f t : ℕ, 1 ≤ m →
    (m+f)*(2*J)^2 ≤ k → max 1 t*(2*J)^2 ≤ k →
      let h := min (Real.sqrt ((k:ℝ)^3/(m+f : ℕ))) ((k:ℝ)^2/(max 1 t : ℕ))
      h < cubeScale k →
      let g := thresholdB G m k t f
      IsLeast {N | Budget G m k t f N} g ∧ h / J < g ∧ (g:ℝ) ≤ 12289*h

theorem budgetSide [Fintype W] (rule : FromGrid G p q) (cy : Cyclic G) : TwoLaw G := by
  obtain ⟨L,large,each⟩ := interval rule
  let J := divisorB W L
  have hp : 0 < J := by unfold J divisorB;positivity
  refine ⟨J,hp,?_⟩
  filter_upwards [each,eventually_ge_atTop ((2*J)^3),
    eventually_ge_atTop 1] with k win hk kp
  intro m f t mp few cut
  dsimp only
  intro h
  have eq : scaleB k (m+f) t =
      min (Real.sqrt ((k:ℝ)^3/(m+f : ℕ))) ((k:ℝ)^2/(max 1 t : ℕ)) := by
    unfold scaleB joint
    rw [min_assoc,min_eq_right h.le]
  rw [← eq]
  apply matchB large win hk kp mp few cut
  have cost : 0 < (2*J)^2 := by positivity
  have le := (Nat.le_mul_of_pos_right _ cost).trans few
  rw [eq]
  rcases le_total (Real.sqrt ((k:ℝ)^3/(m+f : ℕ))) ((k:ℝ)^2/(max 1 t : ℕ)) with col|vert
  · rw [min_eq_left col] at h ⊢
    have main := denseB (t:=t) cy mp le (not_le.mpr h)
    unfold joint at main
    rw [min_eq_right h.le] at main
    exact main
  rw [min_eq_right vert] at h ⊢
  have pos : 1 ≤ t := by
    by_contra! z
    rw [max_eq_left (by omega : t ≤ 1),Nat.cast_one,div_one] at h
    apply (not_le_of_gt h)
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [cubeScale_pow,← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast kp) (by decide)
  exact cutB cy mp kp pos ((le_max_right 1 t).trans
    ((Nat.le_mul_of_pos_right _ cost).trans cut))

theorem smallBooks (a : ℕ) (ha : 1 ≤ a) : TwoLaw (Book.adj a) :=
  budgetSide (Book.bookGrid a) (Book.bookCycle ha)

end Rainbow.Damage
