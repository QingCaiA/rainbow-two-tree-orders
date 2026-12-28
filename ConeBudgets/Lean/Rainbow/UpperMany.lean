import Rainbow.Repeat
import Rainbow.Colour
import Rainbow.Converse

/-! A small palette meeting every rainbow copy bounds the number of
simultaneous copies even when their number grows with the palette. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {k n q r : ℕ}

private theorem top_mass (w : Fin k → ℕ) (few : q ≤ k) :
    ∃ F : Finset (Fin k), F.card = q ∧ q*(∑ i, w i) ≤ k*∑ i ∈ F, w i := by
  have pick : ∃ F : Finset (Fin k), F.card = q ∧ ∀ i ∈ F, ∀ j ∉ F, w j ≤ w i := by
    induction q with
    | zero => exact ⟨∅,by simp⟩
    | succ q ih =>
      obtain ⟨F,sz,best⟩ := ih (by omega)
      have pos : 0 < Fᶜ.card := by rw [card_compl,Fintype.card_fin,sz]; omega
      obtain ⟨x,hx,top⟩ := exists_max_image Fᶜ w (card_pos.mp pos)
      refine ⟨insert x F,by rw [card_insert_of_not_mem (mem_compl.mp hx),sz],?_⟩
      intro i hi j hj
      have out : j ∉ F := fun h => hj (mem_insert_of_mem h)
      rcases mem_insert.mp hi with rfl|h
      · exact top _ (mem_compl.mpr out)
      exact best i h j out
  obtain ⟨F,sz,best⟩ := pick
  refine ⟨F,sz,?_⟩
  have tail : q*(∑ i ∈ Fᶜ, w i) ≤ (k-q)*∑ i ∈ F, w i := by
    have ct : Fᶜ.card = k-q := by rw [card_compl,Fintype.card_fin,sz]
    rw [mul_sum,← ct,← sz]
    apply Book.times
    exact fun j hj => Book.below F _ (fun i hi => best i hi j (mem_compl.mp hj))
  rw [← sum_add_sum_compl F w,mul_add]
  refine (Nat.add_le_add_left tail _).trans ?_
  rw [← add_mul,Nat.add_sub_of_le few]

/-- For every distribution there is a realisation with a q-colour
transversal of all rainbow copies. The palette may depend on the distribution. -/
theorem colour_block (cy : Cyclic G) (hk : 1 ≤ k) (w : Fin k → ℕ)
    (ws : (∑ i, w i) = n.choose 2) (few : q ≤ k)
    (big : k*((k-q-1).choose 2) ≤ q*(n.choose 2)) :
    ∃ F : Finset (Fin k), F.card = q ∧ ∃ c : Fin n → Fin n → Fin k,
      Matches w c ∧ ¬ Protected c univ F G := by
  obtain ⟨F,sz,top⟩ := top_mass w few
  rw [ws] at top
  obtain ⟨c,hw,rule⟩ := sharp_colour_converse hk w ws F (by
    rw [sz]
    exact Nat.le_of_mul_le_mul_left (big.trans top) hk)
  refine ⟨F,sz,c,hw,?_⟩
  rintro ⟨f,inj,_,diff,live⟩
  obtain ⟨X,ne,core⟩ := cy
  obtain ⟨x,hx,top⟩ := exists_max_image X f ne
  obtain ⟨y,hy,z,hz,yz,xy,xz,a,b⟩ := core x hx
  have collision := rule _ _ _ ((top _ hy).lt_of_ne (inj.ne xy.symm))
    ((top _ hz).lt_of_ne (inj.ne xz.symm)) (live _ _ a) (live _ _ b)
  rcases diff x y a x z b collision with h|h
  · exact yz h.2
  exact xz h.1

/-- Each component must use a different member of every transversal. -/
theorem transversal [Fintype W] {c : Fin n → Fin n → Fin k} {F : Finset (Fin k)}
    (block : ¬ Protected c univ F G) (copies : Graph.Copy c univ (many G r)) :
    r ≤ F.card := by
  obtain ⟨f,inj,diff⟩ := copies
  have hit (i : Fin r) : ∃ x y : W, G x y ∧ c (f (i,x)) (f (i,y)) ∈ F := by
    by_contra! miss
    apply block
    refine ⟨fun x => f (i,x),fun _ _ e => (Prod.mk.inj
      (inj (mem_univ _) (mem_univ _) e)).2,fun _ => mem_univ _,?_,miss⟩
    intro x y xy u v uv e
    rcases diff (i,x) (mem_univ _) (i,y) (mem_univ _) ⟨rfl,xy⟩
      (i,u) (mem_univ _) (i,v) (mem_univ _) ⟨rfl,uv⟩ e with h|h
    · exact .inl ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
    exact .inr ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
  choose x y h using hit
  let a (i : Fin r) : ↥F := ⟨c (f (i,x i)) (f (i,y i)),(h i).2⟩
  have ai : Function.Injective a := by
    intro i j e
    rcases diff (i,x i) (mem_univ _) (i,y i) (mem_univ _) ⟨rfl,(h i).1⟩
      (j,x j) (mem_univ _) (j,y j) (mem_univ _) ⟨rfl,(h j).1⟩
      (congrArg Subtype.val e) with p|p
    · exact (Prod.mk.inj p.1).1
    exact (Prod.mk.inj p.1).1
  simpa using Fintype.card_le_of_injective a ai

theorem uniform_many [Fintype W] (cy : Cyclic G) (hk : 1 ≤ k)
    (low : q < r) (few : q ≤ k) (big : k*((k-q-1).choose 2) ≤ q*(n.choose 2)) :
    Graph.Universal univ (many G r) k n := by
  intro m hm w ws
  obtain ⟨F,sz,c,hw,block⟩ := colour_block cy hk w ws few
    (big.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hm)))
  refine ⟨c,hw.1,hw.2,fun copies => ?_⟩
  exact not_le_of_gt low ((transversal block copies).trans_eq sz)

private theorem price_large (hr : 2 ≤ r)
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

private theorem lone_le (hk : 1 ≤ k) : cubeScale k ≤ Real.sqrt ((k:ℝ)^3) := by
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    ((cubeScale k)^2)^3 = ((cubeScale k)^3)^2 := by ring
    _ = (k:ℝ)^8 := by rw [cubeScale_pow]; ring
    _ ≤ (k:ℝ)^9 := pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)
    _ = _ := by ring

/-- A finite bound needing no upper bound for the individual component. -/
theorem many_sqrt [Fintype W] (cy : Cyclic G) (hr : 2 ≤ r) (le : r ≤ k) :
    Graph.Universal univ (many G r) k (⌈2*Real.sqrt ((k:ℝ)^3/r)⌉₊+1) :=
  uniform_many cy (by omega) (by omega : r-1 < r) (by omega)
    (price_large hr (Nat.le_ceil _))

/-- Uniform in both k and the multiplicity. The one-component upper
bound and the palette transversal bound apply to the same threshold. -/
theorem many_upper [Fintype W] (cy : Cyclic G) (up : Middle G) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ N : ℕ,
      Graph.Universal univ (many G r) k N ∧
      (N:ℝ) ≤ 12289 * min (cubeScale k) (Real.sqrt ((k:ℝ)^3/r)) := by
  obtain ⟨_,_,big⟩ := up
  filter_upwards [big] with k h
  intro r hr le
  let s := Real.sqrt ((k:ℝ)^3/r)
  by_cases cut : cubeScale k ≤ s
  · obtain ⟨N,least,_,cap⟩ := h
    exact ⟨N,avoid_many hr least.1,by rw [min_eq_left cut]; exact cap⟩
  have two : 2 ≤ r := by
    by_contra! small
    have one : r = 1 := by omega
    apply cut
    unfold s
    rw [one,Nat.cast_one,div_one]
    exact lone_le (by omega)
  have one : 1 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr hr)]
    exact_mod_cast le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨_,many_sqrt cy two le,?_⟩
  rw [min_eq_right (le_of_not_ge cut),Nat.cast_add,Nat.cast_one]
  change (⌈2*s⌉₊:ℝ)+1 ≤ 12289*s
  linarith only [one,Nat.ceil_lt_add_one (show 0 ≤ 2*s by linarith)]

end Rainbow.Damage
