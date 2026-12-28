import Rainbow.Erasure
import Mathlib.Algebra.Group.Fin.Basic

/-! Two fixed deletion patterns, independent of the colour quotas. -/
noncomputable section
namespace Rainbow.Damage
open Finset Book Routes
open scoped Classical
variable {n d M r : ℕ}

private theorem symmetric_shifts [NeZero n] (hd : d < n) :
    ∃ T : Finset (Fin n), 0 ∉ T ∧ (∀ t ∈ T, -t ∈ T) ∧ d ≤ T.card ∧ T.card ≤ d+1 := by
  induction d with
  | zero => exact ⟨∅,by simp⟩
  | succ d ih =>
    obtain ⟨T,out,sym,lo,hi⟩ := ih (by omega)
    by_cases ok : d+1 ≤ T.card
    · exact ⟨T,out,sym,ok,by omega⟩
    have gap : T.card < ((univ : Finset (Fin n)).erase 0).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨x,hx,new⟩ := not_subset.mp (fun h => not_le_of_gt gap (card_le_card h))
    have nz := (mem_erase.mp hx).1
    refine ⟨insert (-x) (insert x T),by simp [out,nz,Ne.symm nz],?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · simp
      rcases mem_insert.mp h with rfl|h
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem (sym t h))
    · have u := card_le_card (subset_insert (-x) (insert x T))
      rw [card_insert_of_not_mem new] at u
      omega
    have u := card_insert_le (-x) (insert x T)
    rw [card_insert_of_not_mem new] at u
    omega

/-- Pair each shift with its inverse. Every degree is d or d+1. -/
theorem cyclic_tight (hd : d < n) (large : M ≤ n*d) :
    ∃ D : Fin n → Fin n → Prop, (∀ x y, D x y ↔ D y x) ∧
      (∀ x, count univ (D x) ≤ d+1) ∧
      M ≤ volume univ (fun x y => x ≠ y ∧ D x y) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨T,out,sym,lo,hi⟩ := symmetric_shifts hd
  let D (x y : Fin n) := y-x ∈ T
  have flip (x y) (a : D x y) : D y x := by
    have h := sym _ a
    rwa [neg_sub] at h
  refine ⟨D,fun x y => ⟨flip x y,flip y x⟩,?_,large.trans ?_⟩
  · intro x
    have cover : sel univ (D x) ⊆ T.image (fun t => t+x) := by
      intro y hy
      exact mem_image.mpr ⟨_,(mem_sel.mp hy).2,sub_add_cancel y x⟩
    exact (card_le_card cover).trans (card_image_le.trans hi)
  · unfold volume
    conv_lhs => lhs; rw [← Fintype.card_fin n,← card_univ]
    apply below
    intro x _
    have cover : T.image (fun t => t+x) ⊆ sel univ (fun y => x ≠ y ∧ D x y) := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      refine mem_sel.mpr ⟨mem_univ _,?_,by unfold D; rwa [add_sub_cancel_right]⟩
      intro e
      have z : t = 0 := add_right_cancel (e.symm.trans (zero_add x).symm)
      exact out (z ▸ ht)
    have inj : Function.Injective (fun t : Fin n => t+x) := fun _ _ e => add_right_cancel e
    exact lo.trans ((card_image_of_injective _ inj).ge.trans (card_le_card cover))

/-- Exact ordered volume of the edge set incident with U. -/
theorem vertex_volume (U : Finset (Fin n)) :
    volume univ (fun x y => x ≠ y ∧ (x ∈ U ∨ y ∈ U)) =
      U.card*(n-1) + (n-U.card)*U.card := by
  let f (x : Fin n) := count univ (fun y => x ≠ y ∧ (x ∈ U ∨ y ∈ U))
  change (∑ x, f x) = _
  rw [← sum_add_sum_compl U]
  have h (x) (hx : x ∈ U) : f x = n-1 := by
    have e : sel univ (fun y => x ≠ y ∧ (x ∈ U ∨ y ∈ U)) = univ.erase x := by
      ext y
      simp [mem_sel,hx,ne_comm]
    unfold f count
    rw [e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have l (x) (hx : x ∈ Uᶜ) : f x = U.card := by
    have nx := mem_compl.mp hx
    have e : sel univ (fun y => x ≠ y ∧ (x ∈ U ∨ y ∈ U)) = U := by
      ext y
      simp only [mem_sel,mem_univ,true_and,nx,false_or]
      exact ⟨And.right,fun hy => ⟨fun eq => nx (eq.symm ▸ hy),hy⟩⟩
    unfold f count
    rw [e]
  rw [sum_const_nat h,sum_const_nat l,card_compl,Fintype.card_fin]

end Rainbow.Damage
