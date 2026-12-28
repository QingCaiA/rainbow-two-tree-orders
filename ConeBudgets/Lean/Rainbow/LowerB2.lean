import Rainbow.BatchB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {s m f k n t L J p q : ℕ}

def scaleB (k s t : ℕ) : ℝ := min (joint k s) ((k:ℝ)^2/(max 1 t : ℕ))

theorem held [Fintype W] (win : Window G L k n) (hk : 1 ≤ k) (nk : k ≤ n)
    (room : 4*L*s*(Fintype.card W+1)^2*n^2 ≤ k^3) (cut : 2*L*t*n ≤ k^2) :
    ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ m f : ℕ, m+f ≤ s → ∀ (U₀ : Finset (Fin n)) (B₀ : Finset (Fin k)),
      U₀.card ≤ t → B₀.card ≤ f → Protected c (univ \ U₀) B₀ (many G m) := by
  obtain ⟨w,B,ws,wa,ex,win⟩ := win
  refine ⟨w,ws,ex,?_⟩
  intro c hc m f split U₀ B₀ up bp
  apply packB
  intro X Y hx hy
  let U := U₀ ∪ X
  let F := B₀ ∪ Y
  let V := Fintype.card W
  let a := (V+1)^2
  have uv : U.card ≤ t+s*a := (card_union_le ..).trans (Nat.add_le_add up
    (hx.trans (Nat.mul_le_mul (by omega : m-1 ≤ s)
      ((Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)))))
  have fv : F.card ≤ s*a := by
    apply (card_union_le ..).trans
    have sm : 1 ≤ a := show 0 < _ from by unfold a;positivity
    apply (Nat.add_le_add (bp.trans (Nat.le_mul_of_pos_right _ sm))
      (hy.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.pow_le_pow_left (Nat.le_succ V) _)))).trans
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change 4*L*s*a*n^2 ≤ k^3 at room
  have u : L*(U.card*n) ≤ k^2 := by
    apply Nat.le_of_mul_le_mul_right _ hk
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L (Nat.mul_le_mul_right n uv))).trans
    linarith only [room,Nat.mul_le_mul_right k cut,Nat.mul_le_mul_left (L*s*a*n) nk,
      Nat.zero_le (L*s*a*n^2)]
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
      _ ≤ 2*L*(s*a)*(2*n^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ fv) paid
      _ ≤ 2*k^2*k := by linarith only [room,Nat.zero_le (L*s*a*n^2)]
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

end Rainbow.Damage
