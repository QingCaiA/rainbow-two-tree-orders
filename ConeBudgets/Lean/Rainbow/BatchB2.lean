import Rainbow.Limits

/- Extend R83 Repeat.pack_copies while retaining the external exclusions. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W V C : Type*} {c : V → V → C} {G : W → W → Prop} {r k K : ℕ}

def Budget (G : W → W → Prop) (m k t f N : ℕ) :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∃ (U : Finset (Fin n)) (B : Finset (Fin k)), U.card ≤ t ∧ B.card ≤ f ∧
        ¬Protected c (univ \ U) B (many G m)

def thresholdB (G : W → W → Prop) (m k t f : ℕ) := sInf {N | Budget G m k t f N}

private theorem prependB {a : W → V} {f : Fin r × W → V}
    (ai : Function.Injective a) (au : Unique c G a)
    (fi : Function.Injective f) (fu : Unique c (many G r) f)
    {S : Finset V} {B : Finset C}
    (ain : ∀ x, a x ∈ S) (fin : ∀ p, f p ∈ S) (ao : Avoid c G a B) (fo : Avoid c (many G r) f B)
    (apart : ∀ x i y, a x ≠ f (i,y))
    (clear : ∀ x y, G x y → ∀ i u v, c (a x) (a y) ≠ c (f (i,u)) (f (i,v))) :
    Protected c S B (many G (r+1)) := by
  let g (p : Fin (r+1) × W) :=
    Fin.cases (motive := fun _ => V) (a p.2) (fun i => f (i,p.2)) p.1
  have head (x : W) : g (0,x) = a x := rfl
  have tail (i : Fin r) (x : W) : g (i.succ,x) = f (i,x) := by simp [g]
  have loc : ∀ p, g p ∈ S := by
    rintro ⟨i,x⟩
    cases i using Fin.cases
    · rw [head];exact ain x
    rw [tail];exact fin _
  have free : Avoid c (many G (r+1)) g B := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨ij,h⟩
    change i=j at ij
    subst j
    cases i using Fin.cases
    · rw [head,head];exact ao x y h
    rw [tail,tail];exact fo _ _ ⟨rfl,h⟩
  refine ⟨g,?_,loc,?_,free⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [head,head] at e
      exact Prod.ext rfl (ai e)
    · rw [head,tail] at e
      exact (apart _ _ _ e).elim
    · rw [tail,head] at e
      exact (apart _ _ _ e.symm).elim
    rw [tail,tail] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (fi e)
    rfl
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨ij,h⟩ ⟨l,u⟩ ⟨m,v⟩ ⟨lm,q⟩ e
  change i = j at ij
  change l = m at lm
  subst j m
  cases i using Fin.cases <;> cases l using Fin.cases
  · rw [head,head,head,head] at e
    rcases au x y h u v q e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rw [head,head,tail,tail] at e
    exact (clear x y h _ _ _ e).elim
  · rw [tail,tail,head,head] at e
    exact (clear u v q _ _ _ e.symm).elim
  rename_i i l
  rw [tail,tail,tail,tail] at e
  let bump (p : Fin r × W) := (p.1.succ,p.2)
  rcases fu (i,x) (i,y) ⟨rfl,h⟩ (l,u) (l,v) ⟨rfl,q⟩ e with h'|h'
  · exact .inl ⟨congrArg bump h'.1,congrArg bump h'.2⟩
  exact .inr ⟨congrArg bump h'.1,congrArg bump h'.2⟩

theorem packB [Fintype W] [Fintype V] [DecidableEq V] [DecidableEq C]
    {U₀ : Finset V} {B : Finset C}
    (hit : ∀ (U : Finset V) (F : Finset C),
      U.card ≤ (r-1)*Fintype.card W → F.card ≤ (r-1)*(Fintype.card W)^2 →
      Protected c (univ \ (U₀ ∪ U)) (B ∪ F) G) :
    Protected c (univ \ U₀) B (many G r) := by
  induction r with
  | zero =>
    exact ⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1⟩
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hit
    obtain ⟨f,inj,stay,diff,free⟩ := ih (fun U F hu hf => hit U F
      (hu.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      (hf.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))))
    let tint (p : Fin r × W × W) := c (f (p.1,p.2.1)) (f (p.1,p.2.2))
    have hu : (univ.image f).card ≤ r*Fintype.card W :=
      card_image_le.trans (by simp)
    have hf : (univ.image tint).card ≤ r*(Fintype.card W)^2 :=
      card_image_le.trans (by simp [sq])
    obtain ⟨a,ai,loc,au,avoid⟩ := hit _ _ hu hf
    apply prependB ai au inj diff (S:=univ \ U₀) (B:=B)
      (fun x => mem_sdiff.mpr ⟨mem_univ _,fun t =>
        (mem_sdiff.mp (loc x)).2 (mem_union_left _ t)⟩) stay
      (fun x y h t => avoid x y h (mem_union_left _ t)) free
    · intro x i y e
      exact (mem_sdiff.mp (loc x)).2 (mem_union_right _ (mem_image.mpr ⟨(i,y),mem_univ _,e.symm⟩))
    intro x y xy i u v e
    exact avoid _ _ xy (mem_union_right _ (mem_image.mpr ⟨(i,u,v),mem_univ _,e.symm⟩))

end Rainbow.Damage
