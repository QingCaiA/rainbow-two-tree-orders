import Rainbow.LawB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes

lemma floorPower (q : ℕ) (hp : 1 ≤ q) :
    (q:ℝ)^16 ≤ scaleB (q^12) (q^3) 0 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast hp
  apply le_min
  · apply le_min
    · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
        (show 0 ≤ cubeScale (q^12) from Real.rpow_nonneg (by positivity) _)
      rw [cubeScale_pow,Nat.cast_pow]
      exact le_of_eq (by ring)
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity : (0:ℝ) < ↑(q^3))]
    push_cast
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hq (by decide)
  rw [max_eq_left (by decide : 0 ≤ 1),Nat.cast_one,div_one,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ hq (by decide)

lemma constrained (q : ℕ) (hp : 1 ≤ q) {δ : ℝ} (he : δ ≤ (3:ℝ)⁻¹) :
    (q:ℝ)^12 * ((q:ℝ)^9)^δ ≤ (q:ℝ)^15 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast hp
  have h := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq : 1 ≤ (q:ℝ)^9) he
  have z : ((q:ℝ)^9)^((3:ℝ)⁻¹) = (q:ℝ)^3 := by
    have a := Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ (q:ℝ)^3 by positivity)
      (by decide : (3:ℕ) ≠ 0)
    norm_num at a
    rw [← pow_mul] at a
    simpa only [one_div,show (3:ℕ)*3=9 by decide] using a
  rw [z] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (q:ℝ)^12)).trans_eq (by ring)

theorem breaks {W : Type*} {G : W → W → Prop} (g : TriLaw G) (A : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ δ : ℝ, δ ≤ (3:ℝ)⁻¹ →
      A*((q:ℝ)^12 * ((q:ℝ)^9)^δ) < thresholdB G (q^3) (q^12) 0 0 := by
  obtain ⟨J,hJ,ok⟩ := g
  obtain ⟨K,hK⟩ := eventually_atTop.1 ok
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop ((2*J)^2),
    eventually_gt_atTop (A*J),eventually_ge_atTop 1] with q qk big high qp
  have main := hK (q^12) (qk.trans (Nat.le_self_pow (by decide) q))
  have wide : (q^3+0)*(2*J)^2 ≤ q^12 := by
    rw [add_zero]
    apply (Nat.mul_le_mul_left _ big).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right qp (by decide)
  have small : max 1 0*(2*J)^2 ≤ q^12 := by
    simpa using big.trans (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) _)
  have bound := (main (q^3) 0 0 (Nat.pow_pos qp) wide small).2.1
  rw [add_zero] at bound
  intro δ hd
  apply lt_of_le_of_lt _ bound
  apply (mul_le_mul_of_nonneg_left (constrained q qp hd) (Nat.cast_nonneg A)).trans
  rw [le_div_iff₀ (by exact_mod_cast hJ : (0:ℝ) < J)]
  apply le_trans _ (floorPower q qp)
  have h : A*q^15*J ≤ q^16 := by
    rw [mul_right_comm,pow_succ' q 15]
    exact Nat.mul_le_mul_right _ high.le
  exact_mod_cast h

theorem bridgeCounter (A : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ δ : ℝ, δ ≤ (3:ℝ)⁻¹ →
      A*((q:ℝ)^12 * ((q:ℝ)^9)^δ) < thresholdB (family 4 0) (q^3) (q^12) 0 0 :=
  breaks (familyB 4 0 le_rfl) A

end Rainbow.Damage
