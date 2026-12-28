import Rainbow.Model
import Mathlib.Data.Fintype.Prod
import Rainbow.TwoSets

/-! Choose a connector, then realize both rooted copies in sequence. -/
noncomputable section
namespace Rainbow.Link
open Finset
open scoped Classical
variable {A D V C : Type*} {m h : ℕ} {G : A → A → Prop} {J : D → D → Prop}
    {a : A} {d : D} {c : V → V → C} {S : Finset V} {F : Finset C}
    {f : A → V} {g : D → V} {p : ℕ → V}

noncomputable def paste (m : ℕ) (f : A → V) (g : D → V) (p : ℕ → V) : Node A D m → V :=
  Sum.elim f (Sum.elim g (fun i => p (i.val+1)))

theorem path_read (fa : f a = p 0) (gd : g d = p (m+1)) {i : ℕ} (hi : i ≤ m+1) :
    paste m f g p (pos a d m i) = p i := by
  rcases Nat.eq_zero_or_pos i with rfl|t
  · rw [pos_zero]
    exact fa
  rcases hi.eq_or_lt with rfl|u
  · rw [pos_end]
    exact gd
  rw [show i = (i-1)+1 by omega,pos_mid a d (⟨i-1,by omega⟩ : Fin m)]
  rfl

variable [DecidableEq V] [DecidableEq C]

omit [DecidableEq C] in
lemma pasting (tr : Trail c S F p (m+1)) (fa : f a = p 0) (gd : g d = p (m+1))
    (fi : Function.Injective f) (gi : Function.Injective g)
    (fp : ∀ u, f u ∈ verts p (m+1) → u = a)
    (gp : ∀ v, g v ∈ verts p (m+1) → v = d)
    (apart : ∀ u v, f u ≠ g v) :
    Function.Injective (paste m f g p) := by
  have pi (i j : ℕ) (hi : i ≤ m+1) (hj : j ≤ m+1) (e : p i = p j) : i = j :=
    tr.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
  have ln (u : A) (i : Fin m) : f u ≠ p (i.val+1) := by
    intro e
    obtain rfl := fp u (e.symm ▸ mem_vert p (by omega : i.val+1 ≤ m+1))
    rw [fa] at e
    have := pi _ _ (by omega) (by omega) e
    omega
  have rn (u : D) (i : Fin m) : g u ≠ p (i.val+1) := by
    intro e
    obtain rfl := gp u (e.symm ▸ mem_vert p (by omega : i.val+1 ≤ m+1))
    rw [gd] at e
    have := pi _ _ (by omega) (by omega) e
    omega
  rintro (x|x|i) (y|y|j) eq
  · exact congrArg Sum.inl (fi eq)
  · exact (apart x y eq).elim
  · exact (ln x j eq).elim
  · exact (apart y x eq.symm).elim
  · exact congrArg right (gi eq)
  · exact (rn x j eq).elim
  · exact (ln y i eq.symm).elim
  · exact (rn y i eq.symm).elim
  have e := pi (i.val+1) (j.val+1) (by omega) (by omega) eq
  exact congrArg mid (Fin.ext (by omega))

omit [DecidableEq V] in
theorem colour_glue (sc : ∀ x y, c x y = c y x) (tr : Trail c S F p (m+1))
    (fa : f a = p 0) (gd : g d = p (m+1))
    (uf : Unique c G f) (ug : Unique c J g)
    (af : Avoid c G f (links c p (m+1))) (ag : Avoid c J g (links c p (m+1)))
    (apart : ∀ x y, G x y → ∀ u v, J u v → c (f x) (f y) ≠ c (g u) (g v)) :
    Unique c (Join G a J d m) (paste m f g p) := by
  let k := paste m f g p
  have usePath (x y : Node A D m) (e : Route a d m x y ∨ Route a d m y x) :
      ∃ i < m+1, c (k x) (k y) = c (p i) (p (i+1)) ∧
        ((x = pos a d m i ∧ y = pos a d m (i+1)) ∨
          (y = pos a d m i ∧ x = pos a d m (i+1))) := by
    rcases e with ⟨i,hi,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
    · exact ⟨i,hi,by unfold k; rw [path_read fa gd hi.le,path_read fa gd hi],.inl ⟨rfl,rfl⟩⟩
    exact ⟨i,hi,by unfold k; rw [sc,path_read fa gd hi.le,path_read fa gd hi],.inr ⟨rfl,rfl⟩⟩
  have onPath (x y : Node A D m) (e : Route a d m x y ∨ Route a d m y x) :
      c (k x) (k y) ∈ links c p (m+1) := by
    obtain ⟨i,hi,r,_⟩ := usePath x y e
    rw [r]
    exact mem_link c p hi
  intro x y xy u v uv eq
  change c (k x) (k y) = c (k u) (k v) at eq
  rcases xy with ⟨x,y,rfl,rfl,e⟩|⟨x,y,rfl,rfl,e⟩|e <;>
    rcases uv with ⟨u,v,rfl,rfl,t⟩|⟨u,v,rfl,rfl,t⟩|t
  · rcases uf x y e u v t eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · exact (apart _ _ e _ _ t eq).elim
  · exact (af _ _ e (eq.symm ▸ onPath _ _ t)).elim
  · exact (apart _ _ t _ _ e eq.symm).elim
  · rcases ug x y e u v t eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · exact (ag _ _ e (eq.symm ▸ onPath _ _ t)).elim
  · exact (af _ _ t (eq ▸ onPath _ _ e)).elim
  · exact (ag _ _ t (eq ▸ onPath _ _ e)).elim
  obtain ⟨i,hi,w,ii⟩ := usePath _ _ e
  obtain ⟨j,hj,z,jj⟩ := usePath _ _ t
  have ij : i = j := tr.diff (mem_range.mpr hi) (mem_range.mpr hj) (w.symm.trans (eq.trans z))
  subst j
  rcases ii with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases jj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

variable [Fintype A] [Fintype D]

noncomputable def budget (A : Type*) [Fintype A] (m h : ℕ) :=
  h + (m+2) + Fintype.card A + (Fintype.card A)^2

noncomputable def Protected (c : V → V → C) (S : Finset V) (F : Finset C) {W : Type*} (K : W → W → Prop) :=
  ∃ k : W → V, Function.Injective k ∧ (∀ i, k i ∈ S) ∧ Unique c K k ∧ Avoid c K k F

omit [DecidableEq V] [DecidableEq C] in
theorem copy {W : Type*} [Fintype W] {K : W → W → Prop} (e : Protected c S F K) :
    Graph.Copy c univ K := by
  obtain ⟨k,ik,_,u,_⟩ := e
  exact ⟨k,ik.injOn,fun x _ y _ xy z _ t _ => u x y xy z t⟩

omit [Fintype D] in
theorem assemble (sc : ∀ x y, c x y = c y x) (tr : Trail c S F p (m+1)) (hf : F.card ≤ h)
    (L : Supply c S G a (budget A m h) (p 0))
    (R : Supply c S J d (budget A m h) (p (m+1))) :
    Protected c S F (Join G a J d m) := by
  let U := verts p (m+1)
  let I := F ∪ links c p (m+1)
  have u : U.card ≤ m+2 := verts_le ..
  have i : I.card ≤ h+(m+1) := (card_union_le _ _).trans (Nat.add_le_add hf (links_le ..))
  obtain ⟨f,fa,fi,fs,fp,uf,af⟩ := L U I (by unfold budget; omega) (by unfold budget; omega)
  let T := U ∪ univ.image f
  let K := I ∪ (univ : Finset (A × A)).image (tint c f)
  have t : T.card ≤ budget A m h := by
    have n := (card_union_le _ _).trans (Nat.add_le_add u (card_image_le (s := univ) (f := f)))
    rw [card_univ] at n
    unfold T budget
    omega
  have q : K.card ≤ budget A m h := by
    have n := (card_union_le _ _).trans (Nat.add_le_add i (card_image_le (s := univ) (f := tint c f)))
    rw [card_univ,Fintype.card_prod,← sq] at n
    unfold K budget
    omega
  obtain ⟨g,gd,gi,gs,gp,ug,ag⟩ := R T K t q
  have avoid (v : D) (hv : g v ∈ U) : v = d := gp v (mem_union_left _ hv)
  have apart (x : A) (y : D) : f x ≠ g y := by
    intro e
    have ey := gp y (mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,e⟩))
    subst y
    rw [gd] at e
    have z := fp x (e.symm ▸ mem_vert p (le_refl (m+1)))
    subst x
    rw [fa] at e
    have : 0 = m+1 := tr.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    omega
  refine ⟨paste m f g p,pasting tr fa gd fi gi fp avoid apart,?_,
    colour_glue sc tr fa gd uf ug
      (fun x y xy v => af x y xy (mem_union_right _ v))
      (fun x y xy v => ag x y xy (mem_union_left _ (mem_union_right _ v))) ?_,?_⟩
  · rintro (x|y|j)
    · exact fs x
    · exact gs y
    exact tr.sub (j.val+1) (by omega)
  · intro x y xy u v uv e
    exact ag u v uv (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_univ _,e⟩))
  intro x y xy
  rcases xy with ⟨x,y,rfl,rfl,t⟩|⟨x,y,rfl,rfl,t⟩|⟨j,hj,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩
  · exact fun e => af x y t (mem_union_left _ e)
  · exact fun e => ag x y t (mem_union_left _ (mem_union_left _ e))
  · rw [path_read fa gd hj.le,path_read fa gd hj]
    exact tr.ok j hj
  rw [sc,path_read fa gd hj.le,path_read fa gd hj]
  exact tr.ok j hj

end Rainbow.Link
