import Rainbow.SkewScale
import Rainbow.ScarStock

noncomputable section
namespace Rainbow.Skew
open Finset Filter Canopy Link Damage Scar
open scoped Classical
variable {W : Type*} [Fintype W] [DecidableEq W] {G : W → W → Prop} {a : W}
  {k s t m f n J R : ℕ} {low : Prop}

def Law (G : W → W → Prop) (x : ℕ → ℕ → ℕ → ℝ) :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ m f t : ℕ, 1 ≤ m →
    (m+f)*(2*J)^4 ≤ k → max 1 t*(2*J)^4 ≤ k →
    let z := x k (m+f) t
    let g := thresholdB G m k t f
    IsLeast {N | Damage.Budget G m k t f N} g ∧
    z / J < g ∧ (g:ℝ) ≤ 3145729*z ∧ Scar.Stock G k ⌊z / J⌋₊ (m+f) t

lemma chooseFloor (jp : 1 ≤ J) (kp : 1 ≤ k) (sp : 1 ≤ s)
    (sk : s*(2*J)^4 ≤ k) (tk : max 1 t*(2*J)^4 ≤ k)
    {z : ℝ} (mid : z ≤ scale k s t) (four : low → z ≤ Canopy.rate k)
    (bottom : min (Canopy.rate k) (scale k s t) ≤ z) :
    let n := ⌊z/J⌋₊
    2*k ≤ n ∧ s*n^3*J^3 ≤ k^4 ∧ (low → n^4*J^4 ≤ k^5) ∧ J*t*n ≤ k^2 ∧ 0 ≤ z := by
  have jp' : 0 < (J:ℝ) := by exact_mod_cast jp
  have sp' : 0 < (s:ℝ) := by exact_mod_cast sp
  have tp : (0:ℝ) < (max 1 t : ℕ) := Nat.cast_pos.mpr (show 1 ≤ max 1 t from le_max_left ..)
  have rp : 0 ≤ root k s := Real.rpow_nonneg (by positivity) _
  have kp' : 0 ≤ Canopy.rate k := Real.rpow_nonneg (by positivity) _
  have bound : ((2*k:ℕ):ℝ)*J ≤ z := by
    apply le_trans _ bottom
    apply le_min
    · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) kp'
      rw [fourth]
      have v := (Nat.le_mul_of_pos_left _ sp).trans sk
      exact_mod_cast (show (2*k*J)^4 ≤ k^5 by linarith only [Nat.mul_le_mul_right (k^4) v])
    apply le_min
    · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) rp
      rw [cube,le_div_iff₀ sp']
      have u := (Nat.mul_le_mul_left s (pow_le_pow_right₀
        (show 1 ≤ 2*J by omega) (by decide : 3 ≤ 4))).trans sk
      exact_mod_cast (show (2*k*J)^3*s ≤ k^4 by linarith only [Nat.mul_le_mul_right (k^3) u])
    rw [le_div_iff₀ tp]
    have v := (Nat.mul_le_mul_left (max 1 t) (Nat.le_self_pow (by decide : 4 ≠ 0) (2*J))).trans tk
    exact_mod_cast (show (2*k)*J*max 1 t ≤ k^2 by linarith only [Nat.mul_le_mul_right k v])
  have zp := (show (0:ℝ) ≤ ((2*k:ℕ):ℝ)*J by positivity).trans bound
  let n := ⌊z/J⌋₊
  have le : (n:ℝ)*J ≤ z := (le_div_iff₀ jp').mp (Nat.floor_le (div_nonneg zp jp'.le))
  refine ⟨Nat.le_floor ((le_div_iff₀ jp').mpr bound),?_,?_,?_,zp⟩
  · have u := pow_le_pow_left₀ (by positivity) (le.trans (mid.trans (min_le_left ..))) 3
    rw [cube,le_div_iff₀ sp',mul_pow] at u
    have v : n^3*J^3*s ≤ k^4 := by exact_mod_cast u
    change s*n^3*J^3 ≤ _
    linarith only [v]
  · intro h
    have u := pow_le_pow_left₀ (by positivity) (le.trans (four h)) 4
    rw [fourth,mul_pow] at u
    change n^4*J^4 ≤ _
    exact_mod_cast u
  have u := (le_div_iff₀ tp).mp (le.trans (mid.trans (min_le_right ..)))
  have v : n*J*max 1 t ≤ k^2 := by exact_mod_cast u
  change J*t*n ≤ _
  rw [mul_comm _ n,←mul_assoc]
  exact (Nat.mul_le_mul_left _ (le_max_right ..)).trans v

omit [DecidableEq W] in
theorem conclude (loop : ∀ x, ¬ G x x) (act : Active G) (rule : Estimate G low R)
    (x : ℕ → ℕ → ℕ → ℝ)
    (mid : ∀ k s t, x k s t ≤ scale k s t)
    (four : low → ∀ k s t, x k s t ≤ Canopy.rate k)
    (bottom : ∀ k s t, short k s t ≤ x k s t)
    (top : ∀ᶠ k : ℕ in atTop, ∀ m f t, 1 ≤ m → m+f ≤ k → t ≤ k →
      ∃ N, Damage.Budget G m k t f N ∧ (N:ℝ) ≤ 3145729*x k (m+f) t) :
    Law G x := by
  let J := divi R W
  have jp : 1 ≤ J := show 0 < _ from by unfold J divi;positivity
  refine ⟨J,jp,?_⟩
  filter_upwards [top,eventually_ge_atTop (4*(R+4))] with k hi hk
  intro m f t mp sk tk
  have p : 0 < (2*J)^4 := by positivity
  obtain ⟨N,ok,cap⟩ := hi m f t mp ((Nat.le_mul_of_pos_right _ p).trans sk)
    ((le_max_right 1 t).trans ((Nat.le_mul_of_pos_right _ p).trans tk))
  have least : IsLeast {v | Damage.Budget G m k t f v} (thresholdB G m k t f) :=
    ⟨Nat.sInf_mem ⟨N,ok⟩,fun _ h => Nat.sInf_le h⟩
  obtain ⟨nk,cc,e,d,pos⟩ := chooseFloor (low:=low) jp (by omega) (by omega : 1 ≤ m+f)
    sk tk (mid k _ _) (fun h => four h k _ _) (bottom k _ _)
  have force := Scar.stock rule act loop hk nk (by omega : 1 ≤ m+f) cc e d
  refine ⟨least,?_,(Nat.cast_le.mpr (least.2 ok)).trans cap,force⟩
  apply (Nat.floor_lt (div_nonneg pos (Nat.cast_nonneg J))).mp
  apply lt_of_not_ge
  intro bad
  obtain ⟨w,ws,_,all⟩ := force
  obtain ⟨c,hc,U,F,a',b',no⟩ := least.1 _ bad w ws
  exact no (all c hc m f le_rfl U F a' b')

theorem cycle (sym : ∀ x y, G x y → G y x) (ap : Apex G univ a)
    (test : ∃ i j p q, Four G univ a i j p q) : Damage.Cyclic G := by
  obtain ⟨i,j,u,v,h⟩ := test
  have ai := h.first.2
  have aj := h.second.2
  have ij : i ≠ j := by have h' := h.distinct; simp at h'; exact h'.1.1
  have t := ap.2 _ h.first.1 ai
  have w := ap.2 _ h.second.1 aj
  refine ⟨{a,i,j},⟨a,by simp⟩,?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨i,by simp,j,by simp,ij,ai,aj,t,w⟩
  · exact ⟨a,by simp,j,by simp,aj,ai.symm,ij,sym _ _ t,h.e⟩
  exact ⟨a,by simp,i,by simp,ai,aj.symm,ij.symm,sym _ _ w,sym _ _ h.e⟩

theorem commonEdgeLaw (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (size : 5 ≤ Fintype.card W)
    (test : ∃ i j p q, Four G univ a i j p q)
    (bottle : Bottleneck G univ a) : Law G scale := by
  obtain ⟨_,rule⟩ := middle sym loop p bottle
  refine conclude loop (active sym p) rule scale (fun _ _ _ => le_rfl)
    (fun h => h.elim) (fun _ _ _ => min_le_right ..) ?_
  filter_upwards [eventually_ge_atTop 65536] with k hk
  intro m f t mp sk tk
  obtain ⟨N,h,cap⟩ := upper sym loop p test (cycle sym p.apex test) size hk mp sk tk
  exact ⟨N,h,by linarith only [cap,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]⟩

end Rainbow.Skew
