import Rainbow.Orders
import Rainbow.Model

/-! A rooted version of the rectangle method. Both dimensions may
depend on the later deletion budget, but the root is fixed first. -/
noncomputable section
namespace Rainbow.Link
open Finset Routes
open scoped Classical
variable {A D E V C : Type*} {c : V → V → C} {S T I J : Finset V}
    {h q r : ℕ} {x y : V}

noncomputable def Pair (c : V → V → C) (S : Finset V) (q : ℕ) (x y : V) :=
  ∀ F : Finset C, F.card ≤ q → ∃ z ∈ S, x ≠ z ∧ y ≠ z ∧
    c x z ≠ c y z ∧ c x z ∉ F ∧ c y z ∉ F

theorem pair_flip (p : Pair c S q x y) : Pair c S q y x := by
  intro F k
  obtain ⟨z,s,a,b,d,l,r⟩ := p F k
  exact ⟨z,s,b,a,d.symm,r,l⟩

theorem pair_ne (p : Pair c S q x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,_,_,n,_⟩ := p ∅ (by simp)
  exact n rfl

theorem local_lists (c : V → V → C) (S : Finset V) (q : ℕ) :
    Nonempty (Outside c S q (Pair c S q)) := by
  have get (x y : V) : ∃ F : Finset C, F.card ≤ q ∧
      (¬ Pair c S q x y → ∀ z ∈ S, x ≠ z → y ≠ z → c x z = c y z ∨
        c x z ∈ F ∨ c y z ∈ F) := by
    by_cases p : Pair c S q x y
    · exact ⟨∅,by simp,fun t => (t p).elim⟩
    unfold Pair at p
    push_neg at p
    obtain ⟨F,small,u⟩ := p
    refine ⟨F,small,fun _ z hz xz yz => ?_⟩
    by_contra! fail
    exact fail.2.2 (u z hz xz yz fail.1 fail.2.1)
  choose L h using get
  exact ⟨L,fun x _ y _ => (h x y).1,fun x _ y _ => (h x y).2⟩

/-- Force a particular source label to a chosen point while avoiding U elsewhere. -/
theorem pin [Fintype A] {U : Finset V} (size : Fintype.card A + U.card ≤ I.card)
    (a : A) (hx : x ∈ I) :
    ∃ f : A → V, f a = x ∧ Function.Injective f ∧
      (∀ i, f i ∈ I) ∧ ∀ i, f i ∈ U → i = a := by
  let T := I \ U.erase x
  have ht : x ∈ T := mem_sdiff.mpr ⟨hx,not_mem_erase x U⟩
  have big : Fintype.card A ≤ T.card := by
    have k : I.card ≤ T.card + (U.erase x).card := card_le_card_sdiff_add_card
    have := card_le_card (erase_subset x U)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := ↥T) (by simpa)
  let e := Equiv.swap (g a) (⟨x,ht⟩ : ↥T)
  let f (i : A) := (e (g i)).val
  have eq : f a = x := by simp [f,e]
  have fi : Function.Injective f := fun _ _ h => g.injective (e.injective (Subtype.ext h))
  have loc (i : A) : f i ∈ T := (e (g i)).property
  refine ⟨f,eq,fi,fun i => (mem_sdiff.mp (loc i)).1,?_⟩
  intro i u
  have t : f i = x := Classical.byContradiction fun k =>
    (mem_sdiff.mp (loc i)).2 (mem_erase.mpr ⟨k,u⟩)
  exact fi (t.trans eq.symm)

variable [Fintype A] [Fintype D] [Fintype E]

lemma choose_grid {U : Finset V} (big : Fintype.card A + U.card ≤ I.card)
    (wide : Fintype.card D + U.card ≤ J.card) (dis : Disjoint I J) (a : A) (hx : x ∈ I) :
    ∃ f : A ⊕ D → V, f (.inl a) = x ∧ Function.Injective f ∧
      (∀ i, f (.inl i) ∈ I) ∧ (∀ i, f (.inr i) ∈ J) ∧
      ∀ i, f i ∈ U → i = .inl a := by
  obtain ⟨p,pa,pi,ps,pu⟩ := pin big a hx
  have count : Fintype.card D ≤ (J \ U).card := by
    have := card_le_card_sdiff_add_card (s := J) (t := U)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := ↥(J \ U)) (by simpa)
  let k (i : D) := (g i).val
  have ks (i) : k i ∈ J := (mem_sdiff.mp (g i).property).1
  have ne (i j) : p i ≠ k j := fun e => disjoint_left.mp dis (ps i) (e.symm ▸ ks j)
  refine ⟨Sum.elim p k,pa,?_,ps,ks,?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (pi e)
    · exact (ne i j e).elim
    · exact (ne j i e.symm).elim
    exact congrArg Sum.inr (g.injective (Subtype.ext e))
  rintro (i|j) u
  · exact congrArg Sum.inl (pu i u)
  exact ((mem_sdiff.mp (g j).property).2 u).elim

lemma placement {W : Type*} [Fintype W] {l r : E → W} {f : W → V} {g : E → V}
    (sc : ∀ x y, c x y = c y x) (inj : Function.Injective f)
    (pass : Routes.Placed c l r f g univ) :
    Function.Injective (Sum.elim f g) ∧ Unique c (Adj l r) (Sum.elim f g) := by
  constructor
  · rintro (x|i) (y|j) h
    · exact congrArg Sum.inl (inj h)
    · exact (pass.fresh j (mem_univ _) x h.symm).elim
    · exact (pass.fresh i (mem_univ _) y h).elim
    exact congrArg Sum.inr (pass.inj (mem_univ _) (mem_univ _) h)
  rintro (x|i) (u|v) h (y|j) (w|z) k e <;>
    simp only [Adj,Sum.elim_inl,Sum.elim_inr] at h k e <;> try contradiction
  · obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inl ⟨rfl,rfl⟩
  · rw [sc (g j)] at e
    obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inr ⟨rfl,rfl⟩
  · rw [sc (g i)] at e
    obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
    exact .inr ⟨rfl,rfl⟩
  rw [sc (g i),sc (g j)] at e
  obtain ⟨rfl,rfl⟩ := pass.unique _ (mem_univ _) _ (mem_univ _) _ _ h k e
  exact .inl ⟨rfl,rfl⟩

theorem rooted_grid (sc : ∀ x y, c x y = c y x)
    (si : I ⊆ S) (sj : J ⊆ S) (dis : Disjoint I J)
    (big : Fintype.card A + h ≤ I.card) (wide : Fintype.card D + h ≤ J.card)
    (pairs : ∀ u ∈ I, ∀ v ∈ J, Pair c S (cost A D E + 2*h) u v)
    (l : E → A) (r : E → D) (a : A) (hx : x ∈ I) :
    Supply c S (Routes.Sub l r) (.inl (.inl a)) h x := by
  intro U F hu hf
  haveI : Nonempty V := ⟨x⟩
  obtain ⟨f,fa,fi,fs,ft,fu⟩ := choose_grid (U := U) (D := D) (by omega) (by omega) dis a hx
  let Z (x y : V) := y ∉ S ∨ y ∈ U ∨ c x y ∈ F
  let u := (Sum.inl ∘ l : E → A ⊕ D)
  let v := (Sum.inr ∘ r : E → A ⊕ D)
  have av (i : E) : Available c Z (cost A D E) (f (u i)) (f (v i)) := by
    intro K hk
    let W := K ∪ (F ∪ U.image (c (f (u i))))
    have w : W.card ≤ cost A D E + 2*h := (card_union_le _ _).trans
      (Nat.add_le_add hk (((card_union_le _ _).trans
        (Nat.add_le_add hf (card_image_le.trans hu))).trans (by omega)))
    obtain ⟨z,zs,az,bz,d,p,t⟩ := pairs _ (fs (l i)) _ (ft (r i)) W w
    have out : z ∉ U := fun e => p (mem_union_right _ (mem_union_right _
      (mem_image_of_mem (c (f (u i))) e)))
    refine ⟨z,az,bz,?_,?_,d,fun e => p (mem_union_left _ e),fun e => t (mem_union_left _ e)⟩
    · exact fun e => (e.elim (fun n => n zs) (fun o => o.elim out
        (fun j => p (mem_union_right _ (mem_union_left _ j)))))
    exact fun e => (e.elim (fun n => n zs) (fun o => o.elim out
      (fun j => t (mem_union_right _ (mem_union_left _ j)))))
  obtain ⟨g,pass,safe⟩ := place_available av (by simp [cost]) univ
  obtain ⟨inj,rain⟩ := placement sc fi pass
  refine ⟨Sum.elim f g,fa,inj,?_,?_,rain,?_⟩
  · rintro ((i|j)|e)
    · exact si (fs i)
    · exact sj (ft j)
    exact Classical.byContradiction fun n => safe e (mem_univ _) _ (.inl rfl) (.inl n)
  · rintro (i|e) m
    · exact congrArg Sum.inl (fu i m)
    exact (safe e (mem_univ _) _ (.inl rfl) (.inr (.inl m))).elim
  rintro (i|e) (j|k) edge <;>
    simp only [Routes.Sub,Adj,Sum.elim_inl,Sum.elim_inr] at edge ⊢ <;> try contradiction
  · exact fun z => safe k (mem_univ _) i edge (.inr (.inr z))
  rw [sc]
  exact fun z => safe e (mem_univ _) j edge (.inr (.inr z))

end Rainbow.Link
