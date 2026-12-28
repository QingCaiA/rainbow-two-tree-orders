import Rainbow.RobustOrder

/-! Two competing scales for a growing number of disjoint copies. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {k n r L J p q : ℕ}

theorem Window.pack [Fintype W] (win : Window G L k n) (hk : 1 ≤ k) (nk : k ≤ n)
    (room : 2*L*r*(Fintype.card W+1)^2*n^2 ≤ k^3) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ (many G r) := by
  obtain ⟨w,B,ws,wa,ex,win⟩ := win
  refine ⟨w,ws,ex,?_⟩
  intro c hc
  apply pack_copies
  intro U F hu hf
  let V := Fintype.card W
  let a := (V+1)^2
  have uv : U.card ≤ r*a := hu.trans (Nat.mul_le_mul (Nat.sub_le ..)
    ((Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)))
  have fv : F.card ≤ r*a := hf.trans (Nat.mul_le_mul (Nat.sub_le ..)
    (Nat.pow_le_pow_left (Nat.le_succ V) _))
  change 2*L*r*a*n^2 ≤ k^3 at room
  have u : L*(U.card*n) ≤ k^2 := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ ≤ L*(r*a*n)*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ uv)) nk
      _ ≤ 2*L*r*a*n^2 := by linarith only [Nat.zero_le (L*r*a*n^2)]
      _ ≤ k^2*k := room.trans_eq (by ring)
  let S := univ \ U
  let A := n^2/k+1
  have paid : A*k ≤ 2*n^2 := by
    have low := nk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    unfold A
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (n^2) k
    omega
  have col : L*(F.card*(2*A)) ≤ 2*k^2 := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = 2*L*F.card*(A*k) := by ring
      _ ≤ 2*L*(r*a)*(2*n^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ fv) paid
      _ ≤ 2*k^2*k := by linarith only [room]
  let D := fun _ _ : Fin n => False
  have price : L*chargeRows c S B (spoil c F D) ≤ 2*k^2 := by
    have cost := combined_cost c S F D
    have free : load S D = 0 := by simp [load,D,volume,Book.count,Book.sel]
    rw [free,zero_add] at cost
    apply le_trans _ col
    apply Nat.mul_le_mul_left
    apply ((by_total ..).trans cost).trans
    exact mass_bound c S F A fun i _ => (mass_mono (subset_univ _) Subset.rfl).trans
      ((hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)))
  obtain ⟨f,i,s,t,h,_⟩ := win c hc U F D u (fun _ _ => Iff.rfl) price
  exact ⟨f,i,s,t,h⟩

def joint (k r : ℕ) := min (cubeScale k) (Real.sqrt ((k:ℝ)^3/r))

theorem joint_pos (k r : ℕ) : 0 ≤ joint k r :=
  le_min (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)

theorem joint_floor (hp : 0 < J) (hk : (2*J)^3 ≤ k)
    (pos : 1 ≤ r) (few : r*(2*J)^2 ≤ k) :
    let n := ⌊joint k r / J⌋₊
    2*k ≤ n ∧ n^3*J^3 ≤ k^4 ∧ r*J^2*n^2 ≤ k^3 := by
  let n := ⌊joint k r / J⌋₊
  have hp' : 0 < (J : ℝ) := Nat.cast_pos.mpr hp
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr pos
  have bound : (n:ℝ)*J ≤ joint k r := (le_div_iff₀ hp').mp
    (Nat.floor_le (div_nonneg (joint_pos ..) hp'.le))
  have low := (cube_floor k J hp hk).1
  have tople : n ≤ ⌊cubeScale k / J⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (min_le_left ..) hp'.le)
  refine ⟨?_,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tople 3)).trans
    (cube_floor k J hp hk).2,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ hp']
    apply le_min
    · exact (le_div_iff₀ hp').mp ((Nat.cast_le.mpr low).trans
        (Nat.floor_le (div_nonneg (Real.rpow_nonneg (by positivity) _) hp'.le)))
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ rp]
    exact_mod_cast show (2*k*J)^2*r ≤ k^3 from calc
      _ = (r*(2*J)^2)*k^2 := by ring
      _ ≤ k*k^2 := Nat.mul_le_mul_right _ few
      _ = k^3 := by ring
  have hi := pow_le_pow_left₀ (by positivity) (bound.trans (min_le_right ..)) 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ rp] at hi
  exact_mod_cast show (r:ℝ)*J^2*n^2 ≤ (k:ℝ)^3 by linarith only [hi]

theorem many_lower [Fintype W] (rule : FromGrid G p q) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      ∀ N, Graph.Universal univ (many G r) k N → joint k r / J < N := by
  obtain ⟨L,large,h⟩ := interval rule
  let J := 2*L*(Fintype.card W+1)^2
  have hl : L ≤ J := by
    apply le_trans (show L ≤ 2*L by omega)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hp : 0 < J := by omega
  refine ⟨J,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop ((2*J)^3),eventually_ge_atTop 1] with k win hk pos
  intro r hr few N ok
  let n := ⌊joint k r / J⌋₊
  obtain ⟨a,b,c⟩ := joint_floor hp hk hr few
  have ready := win _ a ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3)).trans b)
  have space : 2*L*r*(Fintype.card W+1)^2*n^2 ≤ k^3 := by
    calc
      _ = r*J*n^2 := by unfold J; ring
      _ ≤ r*J^2*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
      _ ≤ _ := c
  obtain ⟨w,ws,_,force⟩ := ready.pack pos (by omega) space
  apply (Nat.floor_lt (div_nonneg (joint_pos ..) (Nat.cast_nonneg _))).mp
  by_contra! fail
  obtain ⟨c,sc,m,no⟩ := ok n fail w ws
  exact no (force c ⟨sc,m⟩)

end Rainbow.Damage
