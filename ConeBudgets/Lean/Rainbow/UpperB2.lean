import Rainbow.BatchB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {r m k t f n : ℕ}

lemma survivors {c : Fin n → Fin n → Fin k} {F B : Finset (Fin k)}
    (stop : ¬ Protected c univ F G) (copies : Protected c univ B (many G r)) :
    r ≤ (F \ B).card := by
  obtain ⟨f,inj,_,diff,live⟩ := copies
  have hit (i : Fin r) : ∃ x y : W, G x y ∧ c (f (i,x)) (f (i,y)) ∈ F \ B := by
    by_contra! miss
    apply stop
    refine ⟨fun x => f (i,x),fun _ _ e => (Prod.mk.inj
      (inj e)).2,fun _ => mem_univ _,?_,?_⟩
    case refine_2 =>
      exact fun u v uv l => miss u v uv (mem_sdiff.mpr ⟨l,live (i,u) (i,v) ⟨rfl,uv⟩⟩)
    intro x y xy u v uv e
    rcases diff (i,x) (i,y) ⟨rfl,xy⟩
      (i,u) (i,v) ⟨rfl,uv⟩ e with h|h
    · exact .inl ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
    exact .inr ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
  choose x y h using hit
  let a (i : Fin r) : ↥(F \ B) := ⟨c (f (i,x i)) (f (i,y i)),(h i).2⟩
  have ai : Function.Injective a := by
    intro i j e
    rcases diff (i,x i) (i,y i) ⟨rfl,(h i).1⟩
      (j,x j) (j,y j) ⟨rfl,(h j).1⟩
      (congrArg Subtype.val e) with p|p
    · exact (Prod.mk.inj p.1).1
    exact (Prod.mk.inj p.1).1
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective a ai

private theorem priceB (hr : 2 ≤ r)
    (hn : 2*Real.sqrt ((k:ℝ)^3/r) ≤ (n:ℝ)) :
    k*((k-(r-1)-1).choose 2) ≤ (r-1)*((n+1).choose 2) := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have sq := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ rp] at sq
  have pay : 4*k^3 ≤ n^2*r := by
    exact_mod_cast (show (4:ℝ)*k^3 ≤ (n:ℝ)^2*r by linarith only [sq])
  have twice (x : ℕ) : x.choose 2 * 2 = x*(x-1) := by
    simpa using Nat.choose_succ_right_eq x 1
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [mul_assoc,mul_assoc,twice,twice,Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*(k*(k*k)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ 4*k^3 := by ring_nf; omega
    _ ≤ n^2*r := pay
    _ ≤ n^2*(2*(r-1)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      linarith only [Nat.zero_le (n*(r-1))]

private theorem loneB (hk : 1 ≤ k) : cubeScale k ≤ Real.sqrt ((k:ℝ)^3) := by
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    ((cubeScale k)^2)^3 = ((cubeScale k)^3)^2 := by ring
    _ = (k:ℝ)^8 := by rw [cubeScale_pow]; ring
    _ ≤ (k:ℝ)^9 := pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)
    _ = _ := by ring

theorem denseB (cy : Cyclic G) (mp : 1 ≤ m) (le : m+f ≤ k)
    (cut : ¬cubeScale k ≤ Real.sqrt ((k:ℝ)^3/(m+f : ℕ))) :
    ∃ N : ℕ, Budget G m k t f N ∧ (N:ℝ) ≤ 12289*joint k (m+f) := by
  have kp : 1 ≤ k := by omega
  let s := Real.sqrt ((k:ℝ)^3/(m+f : ℕ))
  change ¬cubeScale k ≤ s at cut
  have two : 2 ≤ m+f := by
    by_contra! small
    apply cut
    unfold s
    rw [show m+f=1 by omega,Nat.cast_one,div_one]
    exact loneB kp
  have pos : 1 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr (show 0 < m+f by omega))]
    exact_mod_cast le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨⌈2*s⌉₊+1,?_,?_⟩
  · intro n hn w ws
    have pay := priceB (k:=k) two (Nat.le_ceil _)
    obtain ⟨F,sz,c,mt,no⟩ := colour_block cy kp w ws (by omega : m+f-1 ≤ k)
      (pay.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hn)))
    obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (show f ≤ F.card by omega)
    refine ⟨c,mt,∅,B,by simp,eq.le,?_⟩
    intro g
    rw [sdiff_empty] at g
    have h := survivors no g
    rw [card_sdiff sub] at h
    omega
  unfold joint
  rw [min_eq_right (le_of_not_ge cut),Nat.cast_add,Nat.cast_one]
  change (⌈2*s⌉₊:ℝ)+1 ≤ 12289*s
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 2*s by linarith)]

theorem blend [Fintype W] (cy : Cyclic G) (up : Middle G) :
    ∀ᶠ k : ℕ in atTop, ∀ m f t : ℕ, 1 ≤ m → m+f ≤ k → ∃ N : ℕ,
      Budget G m k t f N ∧ (N:ℝ) ≤ 12289*joint k (m+f) := by
  obtain ⟨_,_,big⟩ := up
  filter_upwards [big] with k one
  intro m f t mp le
  let s := Real.sqrt ((k:ℝ)^3/(m+f : ℕ))
  by_cases cut : cubeScale k ≤ s
  · obtain ⟨N,least,_,cap⟩ := one
    refine ⟨N,?_,by unfold joint;rw [min_eq_left cut];exact cap⟩
    intro n hn w ws
    obtain ⟨c,sym,count,no⟩ := avoid_many mp least.1 n hn w ws
    exact ⟨c,⟨sym,count⟩,∅,∅,by simp,by simp,fun g => no (Link.copy g)⟩
  exact denseB cy mp le cut

lemma takeFirst {c : Fin n → Fin n → Fin k} {U : Finset (Fin n)} {B : Finset (Fin k)}
    (mp : 1 ≤ m) (copies : Protected c U B (many G m)) : Protected c U B G := by
  obtain ⟨f,inj,loc,diff,live⟩ := copies
  let i : Fin m := ⟨0,mp⟩
  refine ⟨fun x => f (i,x),fun _ _ h => (Prod.mk.inj (inj h)).2,
    fun _ => loc _,?_,fun _ _ a => live _ _ ⟨rfl,a⟩⟩
  intro x y xy u v uv e
  rcases diff (i,x) (i,y) ⟨rfl,xy⟩ (i,u) (i,v) ⟨rfl,uv⟩ e with h|h
  · exact .inl ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
  exact .inr ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩

theorem cutB (cy : Cyclic G) (mp : 1 ≤ m) (kp : 1 ≤ k) (pt : 1 ≤ t) (tk : t ≤ k) :
    ∃ N : ℕ, Budget G m k t f N ∧ (N:ℝ) ≤ 12289*((k:ℝ)^2/(max 1 t : ℕ)) := by
  let z := (k:ℝ)^2/t
  have tp : (0:ℝ) < t := by exact_mod_cast pt
  have tk' : (t:ℝ) ≤ k := by exact_mod_cast tk
  have high : (k:ℝ) ≤ z := by
    apply (le_div_iff₀ tp).mpr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left tk' (by positivity)
  have low : 1 ≤ z := (show 1 ≤ (k:ℝ) by exact_mod_cast kp).trans high
  refine ⟨⌈z⌉₊+1,?_,?_⟩
  · intro n hn w ws
    have a := Nat.le_ceil z
    have kt : k ≤ ⌈z⌉₊ := Nat.cast_le.mp (high.trans a)
    obtain ⟨U,_,sz⟩ := exists_subset_card_eq (show t ≤ (univ : Finset (Fin n)).card by simp;omega)
    have val : k^2 ≤ ⌈z⌉₊*t := by exact_mod_cast (div_le_iff₀ tp).mp a
    have pay : (k-1)*(k-2) ≤ U.card*(n-1)+(n-U.card)*U.card := by
      rw [sz]
      apply le_trans (b:=k^2) (by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega))
      apply val.trans
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega : ⌈z⌉₊ ≤ n-1)).trans (Nat.le_add_right ..)
    obtain ⟨c,mt,no⟩ := vertex_obstruction cy kp w ws U pay
    exact ⟨c,mt,U,∅,sz.le,by simp,fun h => no (takeFirst mp h)⟩
  rw [max_eq_right pt,Nat.cast_add,Nat.cast_one]
  change (⌈z⌉₊:ℝ)+1 ≤ 12289*z
  linarith only [low,Nat.ceil_lt_add_one (show 0 ≤ z by linarith)]

end Rainbow.Damage
