import Rainbow.PagesB2

noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {p q : ℕ}

/-- From a protected rectangle and an overload upper bound. -/
theorem gridMiddle [Fintype W] (rule : FromGrid G p q)
    (bound : ∀ k : ℕ, 1 ≤ k → Graph.Universal univ G k ⌈12288*cubeScale k⌉₊) : Middle G := by
  obtain ⟨L,hL,ok⟩ := promote_grid rule
  have g := ok.stock
  unfold Stock at g
  refine ⟨L,hL,?_⟩
  filter_upwards [g,eventually_ge_atTop 1] with k low hk
  have up := bound k hk
  have ex : ∃ N, Graph.Universal univ G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
    apply (Nat.floor_lt (by positivity)).mp
    apply lt_of_not_ge
    intro le
    obtain ⟨w,ws,_,hit⟩ := low
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ le w ws
    exact nc (Link.copy (hit c ⟨sc,m⟩ ∅ ∅ (by simp) (by simp)))
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  linarith only [hn,h',big]

end Rainbow.Damage

namespace Rainbow.Book
open Finset Filter Link Routes Damage
open scoped Classical
variable {t k : ℕ}

theorem spineRoutes (t : ℕ) :
    Packets univ (adj t) (fun _ : Option (Fin t) => l) (fun _ => r) := by
  let H : Option (Fin t) → Node t → Node t → Prop :=
    Option.rec (motive := fun _ => Node t → Node t → Prop)
      (fun x y => x=l ∧ y=r) (fun j x y => (x=l ∨ x=r) ∧ y=leaf j)
  refine ⟨H,?_,?_,?_⟩
  · rintro (_|j) x y g
    · obtain ⟨rfl,rfl⟩ := (show x=l ∧ y=r from g)
      exact ⟨mem_univ _,mem_univ _,.inl (.inl ⟨rfl,rfl⟩)⟩
    rcases (show (x=l ∨ x=r) ∧ y=leaf j from g) with ⟨h|h,rfl⟩
    · exact ⟨mem_univ _,mem_univ _,.inl (.inr (.inl ⟨j,h,rfl⟩))⟩
    exact ⟨mem_univ _,mem_univ _,.inl (.inr (.inr ⟨j,h,rfl⟩))⟩
  · rintro (_|i) (_|j) x y g e
    · rfl
    · change x=l ∧ y=r at g
      rcases g with ⟨rfl,rfl⟩
      simp [H,l,r,leaf] at e
    · rcases (show (x=l ∨ x=r) ∧ y=leaf i from g) with ⟨h|h,rfl⟩ <;>
        subst x <;> simp [H,l,r,leaf] at e
    rcases (show (x=l ∨ x=r) ∧ y=leaf i from g) with ⟨h|h,rfl⟩ <;>
      subst x <;> simpa [H,l,r,leaf] using e
  rintro (_|i)
  · exact ⟨by simp [l,r],.inl (by simp [H])⟩
  exact ⟨by simp [l,r],.inr ⟨leaf i,by simp [l,leaf],by simp [r,leaf],
    by simp [H],by simp [H]⟩⟩

theorem bookTop (ht : 3 ≤ t) (hk : 1 ≤ k) :
    Graph.Universal univ (adj t) k ⌈12288*cubeScale k⌉₊ := by
  apply overload (spineRoutes t) (U:={l,r}) ⟨l,by simp⟩ univ (fun _ _ => by simp) _ hk
  simp [l,r];omega

theorem bookCycle (ht : 1 ≤ t) : Damage.Cyclic (adj t) := by
  let i : Fin t := ⟨0,ht⟩
  let X : Finset (Node t) := {l,r,leaf i}
  have a : adj t l r := .inl (.inl ⟨rfl,rfl⟩)
  have b : adj t l (leaf i) := .inl (.inr (.inl ⟨i,rfl,rfl⟩))
  have d : adj t r (leaf i) := .inl (.inr (.inr ⟨i,rfl,rfl⟩))
  have u : l ∈ X := by simp [X]
  have v : r ∈ X := by simp [X]
  have w : leaf i ∈ X := by simp [X]
  refine ⟨X,⟨_,u⟩,?_⟩
  intro z hz
  simp only [X,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨_,v,_,w,by simp [r,leaf],by simp [l,r],by simp [l,leaf],a,b⟩
  · exact ⟨_,u,_,w,by simp [l,leaf],by simp [l,r],by simp [r,leaf],(simple t).1 _ _ a,d⟩
  exact ⟨_,u,_,v,by simp [l,r],by simp [l,leaf],by simp [r,leaf],
    (simple t).1 _ _ b,(simple t).1 _ _ d⟩

theorem bookLaw (t : ℕ) (ht : 3 ≤ t) : TriLaw (adj t) :=
  tri (bookGrid t) (bookCycle (by omega)) (gridMiddle (bookGrid t) (fun _ => bookTop ht))

end Rainbow.Book
