import Rainbow.LowerB2
import Rainbow.UpperB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {s m f k n t L J p q : ℕ}

lemma floorB (hp : 0 < J) (hk : (2*J)^3 ≤ k)
    (pos : 1 ≤ s) (few : s*(2*J)^2 ≤ k) (cut : max 1 t*(2*J)^2 ≤ k) :
    let n := ⌊scaleB k s t / J⌋₊
    2*k ≤ n ∧ n^3*J^3 ≤ k^4 ∧ s*J^2*n^2 ≤ k^3 ∧ J*t*n ≤ k^2 := by
  let n := ⌊scaleB k s t / J⌋₊
  have hp' : (0:ℝ) < J := Nat.cast_pos.mpr hp
  have tp : (0:ℝ) < (max 1 t : ℕ) := Nat.cast_pos.mpr (show 1 ≤ max 1 t from le_max_left ..)
  have low := joint_floor hp hk pos few
  have le : n ≤ ⌊joint k s / J⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (min_le_left ..) hp'.le)
  refine ⟨?_,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 3)).trans low.2.1,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans low.2.2,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ hp']
    apply le_min
    · exact (le_div_iff₀ hp').mp ((Nat.cast_le.mpr low.1).trans
        (Nat.floor_le (div_nonneg (joint_pos ..) hp'.le)))
    rw [le_div_iff₀ tp]
    have z := (Nat.mul_le_mul_left (max 1 t) (Nat.le_self_pow
      (by decide : 2 ≠ 0) (2*J))).trans cut
    exact_mod_cast (show (2*k)*J*max 1 t ≤ k^2 by
      linarith only [Nat.mul_le_mul_right k z])
  have zero : 0 ≤ scaleB k s t := le_min (joint_pos ..) (by positivity)
  have u : (n:ℝ)*J ≤ scaleB k s t := (le_div_iff₀ hp').mp (Nat.floor_le (div_nonneg zero hp'.le))
  have b := (le_div_iff₀ tp).mp (u.trans (min_le_right ..))
  have h : n*J*max 1 t ≤ k^2 := by exact_mod_cast b
  change J*t*n ≤ _
  rw [mul_comm _ n,← mul_assoc]
  exact (Nat.mul_le_mul_left _ (le_max_right ..)).trans h

def TriLaw (G : W → W → Prop) :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ m f t : ℕ, 1 ≤ m →
    (m+f)*(2*J)^2 ≤ k → max 1 t*(2*J)^2 ≤ k →
      let g := thresholdB G m k t f
      IsLeast {N | Budget G m k t f N} g ∧
      scaleB k (m+f) t / J < g ∧ (g:ℝ) ≤ 12289*scaleB k (m+f) t

noncomputable def divisorB (W : Type*) [Fintype W] (L : ℕ) :=
  4*L*(Fintype.card W+1)^2

lemma matchB [Fintype W] (large : 4 ≤ L)
    (win : ∀ n : ℕ, 2*k ≤ n → n^3*L^3 ≤ k^4 → Window G L k n)
    (hk : (2*divisorB W L)^3 ≤ k) (kp : 1 ≤ k)
    (mp : 1 ≤ m) (few : (m+f)*(2*divisorB W L)^2 ≤ k)
    (cut : max 1 t*(2*divisorB W L)^2 ≤ k)
    (top : ∃ N, Budget G m k t f N ∧ (N:ℝ) ≤ 12289*scaleB k (m+f) t) :
    let g := thresholdB G m k t f
    IsLeast {v | Budget G m k t f v} g ∧
      scaleB k (m+f) t / divisorB W L < g ∧ (g:ℝ) ≤ 12289*scaleB k (m+f) t := by
  unfold divisorB at *
  let J := 4*L*(Fintype.card W+1)^2
  have hl : 2*L ≤ J := (show 2*L ≤ 4*L by omega).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hp : 0 < J := by omega
  have hp' : (0:ℝ) < J := Nat.cast_pos.mpr hp
  obtain ⟨N,ok,hi⟩ := top
  have least : IsLeast {v | Budget G m k t f v} (thresholdB G m k t f) :=
    ⟨Nat.sInf_mem ⟨N,ok⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨least,?_,(Nat.cast_le.mpr (least.2 ok)).trans hi⟩
  have zero : 0 ≤ scaleB k (m+f) t := le_min (joint_pos ..) (by positivity)
  apply (Nat.floor_lt (div_nonneg zero hp'.le)).mp
  apply lt_of_not_ge
  intro small
  let n := ⌊scaleB k (m+f) t / J⌋₊
  obtain ⟨a,b,c,d⟩ := floorB hp hk (by omega : 1 ≤ m+f) few cut
  have sub : L ≤ J := by omega
  have zj := Nat.le_self_pow (by decide : 2 ≠ 0) J
  have room : 4*L*(m+f)*(Fintype.card W+1)^2*n^2 ≤ k^3 := by
    change (m+f)*J^2*n^2 ≤ _ at c
    rw [show 4*L*(m+f)*(Fintype.card W+1)^2=(m+f)*J by unfold J;ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zj)).trans c
  have allow := (Nat.mul_le_mul_left (n^3) (Nat.pow_le_pow_left sub 3)).trans b
  obtain ⟨w,sum,_,hit⟩ := held (win n a allow) kp (by omega : k ≤ n) room
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)).trans d)
  obtain ⟨col,mt,U,B,u,v,no⟩ := least.1 n small w sum
  exact no (hit col mt m f le_rfl U B u v)

set_option maxHeartbeats 1000000 in
theorem tri [Fintype W] (rule : FromGrid G p q) (cy : Cyclic G) (up : Middle G) :
    TriLaw G := by
  obtain ⟨L,large,each⟩ := interval rule
  let J := 4*L*(Fintype.card W+1)^2
  have hl : 2*L ≤ J := (show 2*L ≤ 4*L by omega).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hp : 0 < J := by omega
  refine ⟨J,hp,?_⟩
  filter_upwards [each,blend cy up,eventually_ge_atTop ((2*J)^3),
    eventually_ge_atTop 1] with k win paint hk kp
  intro m f t mp few cut
  have cost : 0 < (2*J)^2 := by positivity
  have le := (Nat.le_mul_of_pos_right _ cost).trans few
  have top : ∃ N, Budget G m k t f N ∧ (N:ℝ) ≤ 12289*scaleB k (m+f) t := by
    by_cases colour : joint k (m+f) ≤ (k:ℝ)^2/(max 1 t : ℕ)
    · rw [scaleB,min_eq_left colour]
      exact paint m f t mp le
    have pos : 1 ≤ t := by
      by_contra! z
      apply colour
      rw [max_eq_left (by omega : t ≤ 1),Nat.cast_one,div_one]
      apply min_le_of_left_le
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      rw [cubeScale_pow,← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast kp) (by decide)
    have tk := (le_max_right 1 t).trans ((Nat.le_mul_of_pos_right _ cost).trans cut)
    rw [scaleB,min_eq_right (le_of_not_ge colour)]
    exact cutB cy mp kp pos tk
  exact matchB large win hk kp mp few cut top

theorem familyB (a b : ℕ) (ha : 4 ≤ a) : TriLaw (family a b) := by
  obtain ⟨_,_,rule⟩ := spliced_grid (pole a) (pole a) () (pole 2) (pole 2) () b
  exact tri rule (cyclic_family a b) (example_family a b ha).2.2.1

end Rainbow.Damage
