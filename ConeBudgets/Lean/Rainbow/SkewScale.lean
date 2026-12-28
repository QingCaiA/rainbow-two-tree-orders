import Rainbow.SkewPay
import Rainbow.Decision

noncomputable section
namespace Rainbow.Skew
open Finset Filter Link Damage Cuts
open Canopy (rate fourth Grown Four rooted)
open scoped Classical
variable {W : Type*} [Fintype W] [DecidableEq W] {G : W → W → Prop} {a : W}
  {k s m f t n : ℕ}

def root (k s : ℕ) : ℝ := ((k:ℝ)^4 / s)^((1:ℝ)/3)
def scale (k s t : ℕ) : ℝ := min (root k s) ((k:ℝ)^2 / (max 1 t : ℕ))
def short (k s t : ℕ) : ℝ := min (Canopy.rate k) (scale k s t)

lemma cube (k s : ℕ) : (root k s)^3 = (k:ℝ)^4 / s := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma rootOne (k : ℕ) : root k 1 = cubeScale k := by
  have h : 0 ≤ root k 1 := Real.rpow_nonneg (by positivity) _
  have h' : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  have eq : (root k 1)^3 = (cubeScale k)^3 := by rw [cube,cubeScale_pow];simp
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h' eq.le)
    (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h eq.ge)

theorem shape (hk : 65536 ≤ k) (hs : 2 ≤ s) (sk : s ≤ k) :
    ∃ g r : ℕ, r ≤ k ∧ 128*k ≤ g*r ∧
      k * (g * edges (2*r)) ≤ (s-1) * edges (Fintype.card (Space g k r)) ∧
      2*k < Fintype.card (Space g k r) ∧
      (Fintype.card (Space g k r):ℝ) ≤ 3072*root k s := by
  have sp : 1 ≤ s := by omega
  have kp : 1 ≤ k := by omega
  have ex : ∃ g : ℕ, 512^3*k ≤ s*g^3 := by
    refine ⟨k,?_⟩
    have a : 512^3 ≤ k^2 := by
      have := Nat.pow_le_pow_left hk 2
      omega
    exact (Nat.mul_le_mul_right k a).trans ((show k^2*k=k^3 by ring).le.trans
      (Nat.le_mul_of_pos_left _ sp))
  let g := Nat.find ex
  have lo : 512^3*k ≤ s*g^3 := Nat.find_spec ex
  have gl : 512 ≤ g := by
    by_contra! no
    have a : g^3 < 512^3 := Nat.pow_lt_pow_left no (by decide)
    exact (not_lt.mpr lo) ((Nat.mul_le_mul_right _ sk).trans_lt
      ((Nat.mul_lt_mul_of_pos_left a kp).trans_eq (mul_comm ..)))
  have gk : g ≤ k := Nat.find_min' ex (by
    have a : 512^3 ≤ k^2 := by have := Nat.pow_le_pow_left hk 2; omega
    exact (Nat.mul_le_mul_right k a).trans ((show k^2*k=k^3 by ring).le.trans
      (Nat.le_mul_of_pos_left _ sp)))
  have prev : s*(g-1)^3 < 512^3*k := lt_of_not_ge (Nat.find_min ex (show g-1 < g by omega))
  have gh : s*g^3 ≤ 1024^3*k := by
    have a := Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show g ≤ 2*(g-1) by omega) 3)
    linarith only [a,prev]
  let r := 128*k/g+1
  have rlo : 128*k ≤ g*r := by
    have a : 128*k < 128*k/g*g+g := Nat.lt_div_mul_add (by omega : 0 < g)
    unfold r
    rw [mul_add,mul_comm g (128*k/g),mul_one]
    omega
  have rhi : g*r ≤ 129*k := by
    unfold r
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (128*k) g
    omega
  have rk : r ≤ k := by have := Nat.mul_le_mul_right r gl;omega
  let N := g*(k+2*r)
  have low : g*k ≤ N := Nat.mul_le_mul_left _ (by omega)
  have big : 2*k < N := by have := Nat.mul_le_mul_right k gl;omega
  have room : N*N ≤ 4*edges N := by linarith only [twice N,Nat.mul_le_mul_left N (show 2 ≤ N by omega)]
  have bill : k*(g*edges (2*r)) ≤ (s-1)*edges N := by
    have b : edges (2*r) ≤ 2*r^2 := by linarith only [twice (2*r),Nat.zero_le r]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*g by omega)
    calc
      _ ≤ 8*g*(k*(g*(2*r^2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
      _ = 16*(g*r)^2*k := by ring
      _ ≤ 16*(129*k)^2*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rhi _))
      _ ≤ s*g^3*k^2 := by linarith only [Nat.mul_le_mul_right (k^2) lo,Nat.zero_le (k^3)]
      _ = s*g*((g*k)*(g*k)) := by ring
      _ ≤ (2*(s-1))*g*(4*edges N) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
        ((Nat.mul_le_mul low low).trans room)
      _ = _ := by ring
  refine ⟨g,r,rk,rlo,by rw [space_size];exact bill,by rw [space_size];exact big,?_⟩
  have cap : N ≤ 3*(g*k) := by unfold N;linarith only [Nat.mul_le_mul_left g rk]
  have h : N^3*s ≤ 3072^3*k^4 := by
    linarith only [Nat.mul_le_mul_right s (Nat.pow_le_pow_left cap 3),Nat.mul_le_mul_right (k^3) gh]
  have rp : 0 ≤ root k s := Real.rpow_nonneg (by positivity) _
  rw [space_size]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,cube,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (show 0 < s by omega) : (0:ℝ)<s)]
  exact_mod_cast h

theorem fundCopies (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (test : ∃ i j p q, Four G univ a i j p q)
    (hk : 65536 ≤ k) (mp : 1 ≤ m) (hs : 2 ≤ m+f) (sk : m+f ≤ k) :
    ∃ N : ℕ, Damage.Budget G m k t f N ∧ (N:ℝ) ≤ 3072*root k (m+f) := by
  obtain ⟨g,r,rk,en,res,big,hi⟩ := shape hk hs sk
  refine ⟨_,?_,hi⟩
  intro n hn w ws
  obtain ⟨F,sz,c,mt,no⟩ := wall sym loop p test (by omega) rk en
    (by omega : 1 ≤ m+f-1) (by omega) res big hn w ws
  obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (show f ≤ F.card by omega)
  refine ⟨c,mt,∅,B,by simp,eq.le,?_⟩
  intro g'
  rw [sdiff_empty] at g'
  have h := survivors no g'
  rw [card_sdiff sub] at h
  omega

theorem upper (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (test : ∃ i j p q, Four G univ a i j p q)
    (cy : Damage.Cyclic G) (size : 5 ≤ Fintype.card W)
    (hk : 65536 ≤ k) (mp : 1 ≤ m) (sk : m+f ≤ k) (tk : t ≤ k) :
    ∃ N : ℕ, Damage.Budget G m k t f N ∧ (N:ℝ) ≤ 49153*scale k (m+f) t := by
  have kp : 1 ≤ k := by omega
  have rp : 0 ≤ root k (m+f) := Real.rpow_nonneg (by positivity) _
  by_cases a' : root k (m+f) ≤ (k:ℝ)^2 / (max 1 t : ℕ)
  · rw [scale,min_eq_left a']
    by_cases sm : m+f = 1
    · rw [sm,rootOne]
      obtain ⟨N,least,cap⟩ := Gem.tree_bound ((rooted sym loop).mp p).1 (by simpa) (by omega : 4096 ≤ k)
      refine ⟨N,?_,cap⟩
      intro n hn w ws
      obtain ⟨c,sc,count,no⟩ := Damage.avoid_many mp least.1 n hn w ws
      exact ⟨c,⟨sc,count⟩,∅,∅,by simp,by simp,fun g => no (Link.copy g)⟩
    obtain ⟨N,h,v⟩ := fundCopies (t:=t) sym loop p test hk mp (by omega) sk
    exact ⟨N,h,by linarith only [v,rp]⟩
  have pos : 1 ≤ t := by
    by_contra! small
    apply a'
    rw [max_eq_left (by omega : t ≤ 1),Nat.cast_one,div_one]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [cube,div_le_iff₀ (by exact_mod_cast (show 0 < m+f by omega) : (0:ℝ)<(m+f:ℕ)),← pow_mul]
    exact (pow_le_pow_right₀ (by exact_mod_cast kp : (1:ℝ)≤k) (by decide : 4 ≤ 2*3)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ m+f by omega)))
  rw [scale,min_eq_right (le_of_not_ge a')]
  obtain ⟨N,h,v⟩ := cutB (f:=f) cy mp kp pos tk
  exact ⟨N,h,by linarith only [v,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]⟩

end Rainbow.Skew
