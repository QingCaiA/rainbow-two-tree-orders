import Rainbow.Graph
import Mathlib.Data.Fintype.Sum

/-! Two arbitrary rooted finite graphs on disjoint labelled vertex sets.
The connector has m internal vertices, hence m+1 edges. -/
noncomputable section
namespace Rainbow.Link
open Finset
open scoped Classical
variable {A D V C : Type*} {m : ℕ} {G : A → A → Prop} {J : D → D → Prop}
    {a : A} {d : D} {c : V → V → C}

noncomputable abbrev Node (A D : Type*) (m : ℕ) := A ⊕ (D ⊕ Fin m)

noncomputable abbrev left (x : A) : Node A D m := .inl x
noncomputable abbrev right (x : D) : Node A D m := .inr (.inl x)
noncomputable abbrev mid (i : Fin m) : Node A D m := .inr (.inr i)

noncomputable def pos (a : A) (d : D) (m i : ℕ) : Node A D m :=
  if i = 0 then left a else if hi : i-1 < m then mid ⟨i-1,hi⟩ else right d

theorem pos_zero (a : A) (d : D) (m : ℕ) : pos a d m 0 = left a := by simp [pos]
theorem pos_end (a : A) (d : D) (m : ℕ) : pos a d m (m+1) = right d := by simp [pos]
theorem pos_mid (a : A) (d : D) (i : Fin m) : pos a d m (i.val+1) = mid i := by
  simp [pos,i.isLt]

noncomputable def Route (a : A) (d : D) (m : ℕ) (x y : Node A D m) :=
  ∃ i < m+1, x = pos a d m i ∧ y = pos a d m (i+1)

noncomputable def Join (G : A → A → Prop) (a : A) (J : D → D → Prop) (d : D) (m : ℕ)
    (x y : Node A D m) :=
  (∃ u v, x = left u ∧ y = left v ∧ G u v) ∨
  (∃ u v, x = right u ∧ y = right v ∧ J u v) ∨ Route a d m x y ∨ Route a d m y x

noncomputable def Unique (c : V → V → C) (G : A → A → Prop) (f : A → V) :=
  ∀ x y, G x y → ∀ u v, G u v → c (f x) (f y) = c (f u) (f v) →
    (x=u ∧ y=v) ∨ (x=v ∧ y=u)

noncomputable def Avoid (c : V → V → C) (G : A → A → Prop) (f : A → V) (F : Finset C) :=
  ∀ x y, G x y → c (f x) (f y) ∉ F

/-- The choice of root precedes both exclusions. U may contain the root. -/
noncomputable def Supply (c : V → V → C) (S : Finset V) (G : A → A → Prop) (a : A) (h : ℕ) (x : V) :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ f : A → V, f a = x ∧ Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ (∀ i, f i ∈ U → i = a) ∧ Unique c G f ∧ Avoid c G f F

variable [Fintype A] [Fintype D]

theorem restrict_left (p : Graph.Copy c univ (Join G a J d m)) : Graph.Copy c univ G := by
  obtain ⟨f,inj,u⟩ := p
  refine ⟨fun x => f (left x),fun _ _ _ _ e => Sum.inl.inj (inj (mem_univ _) (mem_univ _) e),?_⟩
  intro x _ y _ xy z _ w _ zw e
  rcases u _ (mem_univ _) _ (mem_univ _) (.inl ⟨x,y,rfl,rfl,xy⟩)
    _ (mem_univ _) _ (mem_univ _) (.inl ⟨z,w,rfl,rfl,zw⟩) e with h|h
  · exact .inl ⟨Sum.inl.inj h.1,Sum.inl.inj h.2⟩
  exact .inr ⟨Sum.inl.inj h.1,Sum.inl.inj h.2⟩

theorem restrict_right (p : Graph.Copy c univ (Join G a J d m)) : Graph.Copy c univ J := by
  obtain ⟨f,inj,u⟩ := p
  refine ⟨fun x => f (right x),fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj
    (inj (mem_univ _) (mem_univ _) e)),?_⟩
  intro x _ y _ xy z _ w _ zw e
  rcases u _ (mem_univ _) _ (mem_univ _) (.inr (.inl ⟨x,y,rfl,rfl,xy⟩))
    _ (mem_univ _) _ (mem_univ _) (.inr (.inl ⟨z,w,rfl,rfl,zw⟩)) e with h|h
  · exact .inl ⟨Sum.inl.inj (Sum.inr.inj h.1),Sum.inl.inj (Sum.inr.inj h.2)⟩
  exact .inr ⟨Sum.inl.inj (Sum.inr.inj h.1),Sum.inl.inj (Sum.inr.inj h.2)⟩

theorem upper {k N : ℕ} (up : Graph.Universal univ G k N ∨ Graph.Universal univ J k N) :
    Graph.Universal univ (Join G a J d m) k N := by
  intro n hn w hw
  rcases up with u|u
  · obtain ⟨c,s,h,t⟩ := u n hn w hw
    exact ⟨c,s,h,fun e => t (restrict_left e)⟩
  obtain ⟨c,s,h,t⟩ := u n hn w hw
  exact ⟨c,s,h,fun e => t (restrict_right e)⟩

end Rainbow.Link
