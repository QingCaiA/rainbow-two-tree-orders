import Rainbow.LocalLoss

/-! Integer bounds, including the floors in the prescribed order. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Routes
variable {k n L u t A : ℕ}

theorem small_product (room : n^3 * L^3 ≤ k^4) (small : u^3 ≤ k^2) :
    L*(u*n) ≤ k^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
  calc
    _ = u^3 * (n^3 * L^3) := by ring
    _ ≤ k^2 * k^4 := Nat.mul_le_mul small room
    _ = _ := by ring

theorem small_palette (pos : 0 < k) (wide : 4 ≤ L) (room : n^3 * L^3 ≤ k^4)
    (nk : k ≤ n) (small : t^3 ≤ k) :
    2*L*(t*(n^2/k+1)) ≤ k^2 := by
  have km : k ≤ n^2 := nk.trans (Nat.le_self_pow (by decide) _)
  have a : (n^2/k+1)*k ≤ 2*n^2 := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (n^2) k
    omega
  have low : t*(n^2*L^2) ≤ k^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    calc
      _ = t^3 * (n^3*L^3)^2 := by ring
      _ ≤ k * (k^4)^2 := Nat.mul_le_mul small (Nat.pow_le_pow_left room 2)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 2*L*t*((n^2/k+1)*k) := by ring
    _ ≤ 2*L*t*(2*n^2) := Nat.mul_le_mul_left _ a
    _ = 4*(t*(n^2*L)) := by ring
    _ ≤ L*(t*(n^2*L)) := Nat.mul_le_mul_right _ wide
    _ = t*(n^2*L^2) := by ring
    _ ≤ k^2*k := low.trans_eq (by ring)

theorem bounded_cost {c : Fin n → Fin n → Fin k} {w : Fin k → ℕ}
    (pos : 0 < k) (wide : 4 ≤ L) (room : n^3 * L^3 ≤ k^4)
    (nk : k ≤ n) (wa : ∀ i, w i ≤ n^2/k+1) (hc : Matches w c)
    (S : Finset (Fin n)) (B F : Finset (Fin k)) (Z : Fin n → Fin n → Prop)
    (small : F.card^3 ≤ k)
    (edge : L*load S Z ≤ k^2 ∨ ∀ x ∈ S, (degreeLoss S Z x)^3 ≤ k^2) :
    L*chargeRows c S B (spoil c F Z) ≤ 2*k^2 := by
  have card : S.card ≤ n := by simpa using card_le_univ S
  have first : L*load S Z ≤ k^2 := by
    rcases edge with e|e
    · exact e
    obtain ⟨d,bound,thin⟩ : ∃ d, d^3 ≤ k^2 ∧ ∀ x ∈ S, degreeLoss S Z x ≤ d := by
      by_cases p : S.Nonempty
      · obtain ⟨x,hx,h⟩ := exists_max_image S (degreeLoss S Z) p
        exact ⟨_,e x hx,h⟩
      exact ⟨0,by simp,fun x hx => (p ⟨x,hx⟩).elim⟩
    exact (Nat.mul_le_mul_left _ ((by_degree thin).trans
      ((Nat.mul_le_mul_right d card).trans_eq (mul_comm n d)))).trans (small_product room bound)
  have second : L*mass c S F ≤ k^2 := by
    have a := mass_bound c S F (n^2/k+1) fun i _ =>
      (mass_mono (subset_univ _) Subset.rfl).trans
        ((hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)))
    apply (Nat.mul_le_mul_left _ a).trans
    rw [show L*(F.card*(2*(n^2/k+1))) = 2*L*(F.card*(n^2/k+1)) by ring]
    exact small_palette pos wide room nk small
  exact (Nat.mul_le_mul_left L ((by_total ..).trans (combined_cost ..))).trans (by
    rw [mul_add]; omega)

end Rainbow.Damage
