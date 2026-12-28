import Rainbow.LowerMany
import Rainbow.UpperMany
import Rainbow.TriangleReserve
import Rainbow.TightShapes

/-! Converse tests and the joint order law. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Routes Link
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {k n d p q : ℕ}

theorem local_obstruction (cy : Cyclic G) (hk : 1 ≤ k)
    (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (hd : d < n) (big : (k-1)*(k-2) ≤ n*d) :
    ∃ Z : Fin n → Fin n → Prop, (∀ x y, Z x y ↔ Z y x) ∧
      (∀ x, degreeLoss univ Z x ≤ d+1) ∧
      ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ hit c univ ∅ Z G := by
  obtain ⟨Z,sym,cost,vol⟩ := cyclic_tight hd big
  obtain ⟨c,hc,no⟩ := blocks_at_reserve cy hk w ws Z sym vol
  refine ⟨Z,sym,fun x => ?_,c,hc,?_⟩
  · exact (Book.smaller (fun _ _ h => h.2)).trans (cost x)
  rintro ⟨f,i,_,col,_,ok⟩
  exact no ⟨f,i,col,ok⟩

theorem vertex_obstruction (cy : Cyclic G) (hk : 1 ≤ k)
    (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2) (U : Finset (Fin n))
    (big : (k-1)*(k-2) ≤ U.card*(n-1)+(n-U.card)*U.card) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Protected c (univ \ U) ∅ G := by
  obtain ⟨c,hc,no⟩ := blocks_at_reserve cy hk w ws (fun x y => x ∈ U ∨ y ∈ U)
    (fun _ _ => or_comm) (by rwa [vertex_volume])
  refine ⟨c,hc,?_⟩
  rintro ⟨f,i,loc,col,_⟩
  exact no ⟨f,i,col,fun x y _ => not_or.mpr ⟨(mem_sdiff.mp (loc x)).2,(mem_sdiff.mp (loc y)).2⟩⟩

theorem cyclic_family (t m : ℕ) : Cyclic (family t m) := by
  let f : ((Unit ⊕ Unit) ⊕ Fin 2) → Node ((Unit ⊕ Unit) ⊕ Fin t) ((Unit ⊕ Unit) ⊕ Fin 2) m :=
    right
  let x := f (.inl (.inl ()))
  let y := f (.inl (.inr ()))
  let u := f (.inr 0)
  let v := f (.inr 1)
  let S : Finset _ := {x,y,u,v}
  have sx : x ∈ S := by simp [S]
  have sy : y ∈ S := by simp [S]
  have su : u ∈ S := by simp [S]
  have sv : v ∈ S := by simp [S]
  have edge (a b) (h : Bip 2 a b) : family t m (f a) (f b) :=
    .inr (.inl ⟨a,b,rfl,rfl,h⟩)
  refine ⟨S,⟨x,sx⟩,?_⟩
  intro z hz
  simp only [S,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨u,su,v,sv,by simp [u,v,f,right],by simp [x,u,f,right],by simp [x,v,f,right],
      edge _ _ (.inl rfl),edge _ _ (.inl rfl)⟩
  · exact ⟨u,su,v,sv,by simp [u,v,f,right],by simp [y,u,f,right],by simp [y,v,f,right],
      edge _ _ (.inr rfl),edge _ _ (.inr rfl)⟩
  · exact ⟨x,sx,y,sy,by simp [x,y,f,right],by simp [x,u,f,right],by simp [y,u,f,right],
      edge _ _ (.inl rfl),edge _ _ (.inr rfl)⟩
  exact ⟨x,sx,y,sy,by simp [x,y,f,right],by simp [x,v,f,right],by simp [y,v,f,right],
    edge _ _ (.inl rfl),edge _ _ (.inr rfl)⟩

variable [Fintype W]

def Law (G : W → W → Prop) : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
    ∃ N : ℕ, IsLeast {n | Graph.Universal univ (many G r) k n} N ∧
      joint k r / J < N ∧ (N:ℝ) ≤ 12289*joint k r

theorem joint_law (rule : FromGrid G p q) (cy : Cyclic G) (up : Middle G) : Law G := by
  obtain ⟨J,hj,lower⟩ := many_lower rule
  refine ⟨J,hj,?_⟩
  filter_upwards [lower,many_upper cy up] with k l u
  intro r hr small
  have rk : r ≤ k := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*J)^2)).trans small
  obtain ⟨N,ok,le⟩ := u r hr rk
  have ex : ∃ N, Graph.Universal univ (many G r) k N := ⟨N,ok⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,l r hr small _ (Nat.find_spec ex),
    (Nat.cast_le.mpr (Nat.find_min' ex ok)).trans le⟩

/-- For fixed t and m, all multiplicities in the entire range share the
same constants and the same starting colour count. -/
theorem family_law (t m : ℕ) (ht : 4 ≤ t) : Law (family t m) := by
  obtain ⟨_,_,rule⟩ := spliced_grid (pole t) (pole t) () (pole 2) (pole 2) () m
  exact joint_law rule (cyclic_family t m) (example_family t m ht).2.2.1

end Rainbow.Damage
