import Rainbow.Certificates

/-! A variable number of copies with no repeated colour, even across copies. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Link Routes
open scoped Classical
variable {W V C : Type*} {c : V → V → C} {G : W → W → Prop} {r k K : ℕ}

def many (G : W → W → Prop) (r : ℕ) (x y : Fin r × W) :=
  x.1 = y.1 ∧ G x.2 y.2

private theorem prepend_copy {a : W → V} {f : Fin r × W → V}
    (ai : Function.Injective a) (au : Unique c G a)
    (fi : Function.Injective f) (fu : Unique c (many G r) f)
    (apart : ∀ x i y, a x ≠ f (i,y))
    (clear : ∀ x y, G x y → ∀ i u v, c (a x) (a y) ≠ c (f (i,u)) (f (i,v))) :
    ∃ g : Fin (r+1) × W → V, Function.Injective g ∧ Unique c (many G (r+1)) g := by
  let g (p : Fin (r+1) × W) :=
    Fin.cases (motive := fun _ => V) (a p.2) (fun i => f (i,p.2)) p.1
  have head (x : W) : g (0,x) = a x := rfl
  have tail (i : Fin r) (x : W) : g (i.succ,x) = f (i,x) := by simp [g]
  refine ⟨g,?_,?_⟩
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

/-- The available numbers of vertices and colours are charged separately.
Only the earlier copies consume stock. The host need not be a complete graph
with prescribed quotas for this implication. -/
theorem pack_copies [Fintype W] [Fintype V] [DecidableEq V]
    (hit : ∀ (U : Finset V) (F : Finset C),
      U.card ≤ (r-1)*Fintype.card W → F.card ≤ (r-1)*(Fintype.card W)^2 →
      Protected c (univ \ U) F G) :
    Graph.Copy c univ (many G r) := by
  suffices h : ∃ f : Fin r × W → V, Function.Injective f ∧ Unique c (many G r) f by
    obtain ⟨f,inj,diff⟩ := h
    exact ⟨f,inj.injOn,fun x _ y _ xy u _ v _ => diff x y xy u v⟩
  induction r with
  | zero =>
    exact ⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1⟩
  | succ r ih =>
    rw [Nat.add_sub_cancel] at hit
    obtain ⟨f,inj,diff⟩ := ih (fun U F hu hf => hit U F
      (hu.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      (hf.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))))
    let tint (p : Fin r × W × W) := c (f (p.1,p.2.1)) (f (p.1,p.2.2))
    have hu : (univ.image f).card ≤ r*Fintype.card W :=
      card_image_le.trans (by simp)
    have hf : (univ.image tint).card ≤ r*(Fintype.card W)^2 :=
      card_image_le.trans (by simp [sq])
    obtain ⟨a,ai,loc,au,avoid⟩ := hit _ _ hu hf
    apply prepend_copy ai au inj diff
    · intro x i y e
      exact (mem_sdiff.mp (loc x)).2 (mem_image.mpr ⟨(i,y),mem_univ _,e.symm⟩)
    intro x y xy i u v e
    exact avoid _ _ xy (mem_image.mpr ⟨(i,u,v),mem_univ _,e.symm⟩)

theorem avoid_many [Fintype W] {N : ℕ} (hr : 1 ≤ r)
    (up : Graph.Universal univ G k N) : Graph.Universal univ (many G r) k N := by
  intro n hn w hw
  obtain ⟨c,s,h,no⟩ := up n hn w hw
  refine ⟨c,s,h,fun copy' => no ?_⟩
  obtain ⟨f,inj,diff⟩ := copy'
  let i : Fin r := ⟨0,hr⟩
  refine ⟨fun x => f (i,x),fun _ _ _ _ e => (Prod.mk.inj
    (inj (mem_univ _) (mem_univ _) e)).2,?_⟩
  intro x _ y _ xy u _ v _ uv e
  rcases diff (i,x) (mem_univ _) (i,y) (mem_univ _) ⟨rfl,xy⟩
    (i,u) (mem_univ _) (i,v) (mem_univ _) ⟨rfl,uv⟩ e with a|a
  · exact .inl ⟨(Prod.mk.inj a.1).2,(Prod.mk.inj a.2).2⟩
  exact .inr ⟨(Prod.mk.inj a.1).2,(Prod.mk.inj a.2).2⟩

def Stock (G : W → W → Prop) (K : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / K⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∀ (U : Finset (Fin n)) (F : Finset (Fin k)), U.card^3 ≤ k^2 → F.card^3 ≤ k →
          Protected c (univ \ U) F G

/-- The cutoff in k is independent of r. -/
theorem many_order [Fintype W] (pos : 0 < K) (stock : Stock G K) (up : Middle G) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r*(Fintype.card W+1)^2)^3 ≤ k →
      ∃ N : ℕ, IsLeast {n | Graph.Universal univ (many G r) k n} N ∧
        cubeScale k / K < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨_,_,big⟩ := up
  unfold Stock at stock
  filter_upwards [stock,big] with k hold h
  intro r hr room
  obtain ⟨a,least,_,cap⟩ := h
  have upper := avoid_many hr least.1
  have ex : ∃ n, Graph.Universal univ (many G r) k n := ⟨a,upper⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,(Nat.cast_le.mpr (Nat.find_min' ex upper)).trans cap⟩
  have p : 0 < (K : ℝ) := Nat.cast_pos.mpr pos
  have z : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (div_nonneg z p.le)).mp
  by_contra! le
  obtain ⟨w,ws,_,hit⟩ := hold
  obtain ⟨c,s,t,no⟩ := Nat.find_spec ex _ le w ws
  apply no
  apply pack_copies
  intro U F hu hf
  have v : Fintype.card W ≤ (Fintype.card W + 1)^2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have u := hu.trans (Nat.mul_le_mul (Nat.sub_le ..) v)
  have l := hf.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  exact hit c ⟨s,t⟩ U F ((Nat.pow_le_pow_left u 3).trans
    (room.trans (Nat.le_self_pow (by decide) _))) ((Nat.pow_le_pow_left l 3).trans room)

end Rainbow.Damage
