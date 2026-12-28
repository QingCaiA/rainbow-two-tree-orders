import Rainbow.LawB2

noncomputable section
namespace Rainbow.Book
open Finset Filter Link Routes Damage
open scoped Classical
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S : Finset V} {x y : V} {ex : C} {q t : ℕ}

omit [DecidableEq V] in
theorem pagesB (pair : Pair c S q x y) (cap : 2*t+2 ≤ q) (e : C) :
    ∃ f : Fin t → V, (∀ i, Page c x y (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j))) ∧
      ∀ i, f i ∈ S ∧ e ∉ inks c x y (f i) := by
  induction t with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨f,p,d,h⟩ := ih (by omega)
    let A := univ.biUnion fun i => inks c x y (f i)
    have sz : A.card ≤ t*2 := by
      simpa using card_biUnion_le_card_mul univ (fun i => inks c x y (f i)) 2
        (fun i _ => by unfold inks;exact (card_insert_le ..).trans (by simp))
    obtain ⟨v,hv,xv,yv,ne,a,b⟩ := pair (insert e (insert (c x y) A))
      ((card_insert_le ..).trans (by have := card_insert_le (c x y) A;omega))
    simp only [mem_insert,not_or] at a b
    have dis (i) : Disjoint (inks c x y v) (inks c x y (f i)) := by
      refine disjoint_left.mpr ?_
      intro z h1 h2
      have hz : z ∈ A := mem_biUnion.mpr ⟨i,mem_univ _,h2⟩
      simp only [inks,mem_insert,mem_singleton] at h1
      rcases h1 with rfl|rfl
      · exact a.2.2 hz
      exact b.2.2 hz
    let g : Fin (t+1) → V := Fin.cases v f
    refine ⟨g,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨xv,yv,ne,a.2.1,b.2.1⟩
      | succ i => simpa [g] using p i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun u => (u rfl).elim
      · rename_i j;intro _;simpa [g] using dis j
      · rename_i i;intro _;simpa [g] using (dis i).symm
      rename_i i j
      intro u;simpa [g] using d i j (fun z => u (congrArg Fin.succ z))
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨hv,by simp [g,inks,Ne.symm a.1,Ne.symm b.1]⟩
    | succ i => simpa [g] using h i

omit [DecidableEq V] in
theorem drawB (sc : ∀ x y, c x y = c y x) (hx : x ∈ S) (hy : y ∈ S)
    (pair : Pair c S (2*t+2) x y) (clean : c x y ≠ ex) : Protected c S {ex} (adj t) := by
  have xy := pair_ne pair
  obtain ⟨f,p,d,ok⟩ := pagesB pair le_rfl ex
  let g (a : Node t) := Option.rec (motive := fun _ => V) x (fun b' => Option.rec (motive := fun _ => V) y f b') a
  have dis (i j : Fin t) {z : C} (u : z ∈ inks c x y (f i)) (v' : z ∈ inks c x y (f j)) :
      i = j := by
    by_contra e
    exact disjoint_left.mp (d i j e) u v'
  have inj : Function.Injective f := by
    intro i j e
    exact dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
  have read₀ : g l = x := rfl
  have read₁ : g r = y := rfl
  have read₂ (i : Fin t) : g (leaf i) = f i := rfl
  have lx (i) := (p i).xv
  have ry (i) := (p i).yv
  have same (a b' u w : Node t) (h₁ : arc a b') (h₂ : arc u w)
      (e : c (g a) (g b') = c (g u) (g w)) : a = u ∧ b' = w := by
    rcases h₁ with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩ <;>
      rcases h₂ with ⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩ <;>
      simp only [read₀,read₁,read₂] at e
    · exact ⟨rfl,rfl⟩
    · exact ((p j).left e.symm).elim
    · exact ((p j).right e.symm).elim
    · exact ((p i).left e).elim
    · have eq := dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
      rw [eq]; exact ⟨rfl,rfl⟩
    · have eq := dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
      subst j; exact ((p i).diff e).elim
    · exact ((p i).right e).elim
    · have eq := dis i j (z := c y (f i)) (by simp [inks]) (by simp [inks,e])
      subst j; exact ((p i).diff e.symm).elim
    · have eq := dis i j (z := c y (f i)) (by simp [inks]) (by simp [inks,e])
      rw [eq]; exact ⟨rfl,rfl⟩
  have good (a b : Node t) (h : arc a b) : c (g a) (g b) ≠ ex := by
    rcases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact clean
    · exact fun z => (ok i).2 (by rw [read₀,read₂] at z;exact mem_insert.mpr (.inl z.symm))
    exact fun z => (ok i).2 (by rw [read₁,read₂] at z;exact mem_insert.mpr (.inr (mem_singleton.mpr z.symm)))
  have col : Avoid c (adj t) g {ex} := by
    rintro a b (h|h) z
    · exact good _ _ h (mem_singleton.mp z)
    exact good _ _ h ((sc ..).trans (mem_singleton.mp z))
  have loc : ∀ i, g i ∈ S := by
    rintro (_|(_|i))
    · exact hx
    · exact hy
    exact (ok i).1
  refine ⟨g,?_,loc,?_,col⟩
  · rintro (_|(_|i)) (_|(_|j)) <;>
      simp [g,xy,Ne.symm xy,lx,ry,fun i => Ne.symm (lx i),fun i => Ne.symm (ry i),inj.eq_iff]
  rintro a _b (u|u) i j (v'|v') e
  · exact Or.inl (same _ _ _ _ u v' e)
  · exact Or.inr (same _ _ _ _ u v' (e.trans (sc _ _)))
  · exact Or.inr (same _ _ _ _ u v' ((sc _ _).trans e)).symm
  · exact Or.inl (same _ _ _ _ u v' ((sc _ _).trans (e.trans (sc _ _)))).symm


theorem bookGrid (t : ℕ) : FromGrid (adj t) 1 (2*t+2) := by
  intro V C _ _ c S e sc b
  obtain ⟨I,u,a,J,v,d,_,law⟩ := b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < J.card by omega)
  exact drawB sc (v hj) (u hi) (law i hi j hj).1 (law i hi j hj).2

end Rainbow.Book

