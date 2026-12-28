import Rainbow.BoughCount
import Rainbow.SkewLaw

namespace Rainbow.Bough
open Canopy Finset Filter
open scoped Classical
set_option linter.unusedSectionVars false
variable {W V C : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W}
  {a b u : W} {o : C}

private def Same (x y u v : W) := (x=u ∧ y=v) ∨ (x=v ∧ y=u)

private lemma chain {x y i j : W} (g : Same x y a b) (h : Same i j a b) :
    Same x y i j := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Same]

private def Good (c : V → V → C) (G : W → W → Prop) (S : Finset W) (f : W → V) :=
  Set.InjOn f ↑S ∧
  ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ i ∈ S, ∀ j ∈ S, G i j →
    c (f x) (f y) = c (f i) (f j) → Same x y i j

variable [Fintype C] {c : V → V → C} {d : ℕ} {x y : V}

private lemma add_good (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (_fresh : u ∉ S) (adj : ∀ v ∈ S, G v u ↔ v = a ∨ v = b)
    {f g : W → V} (good : Good c G S f) (same : ∀ v ∈ S, g v = f v)
    (free : ∀ v ∈ S, g u ≠ f v)
    (diff : c (g a) (g u) ≠ c (g b) (g u))
    (safe : ∀ i ∈ S, ∀ j ∈ S, c (g a) (g u) ≠ c (f i) (f j) ∧
      c (g b) (g u) ≠ c (f i) (f j)) : Good c G (insert u S) g := by
  let A := c (g a) (g u)
  let B := c (g b) (g u)
  have one (v) (hv : v ∈ S) (e : G v u) : (c (g v) (g u) = A ∧ v = a) ∨
      (c (g v) (g u) = B ∧ v = b) := by
    rcases (adj _ hv).mp e with rfl|rfl <;> simp [A,B]
  have cl (i) (hi : i ∈ insert u S) (j) (hj : j ∈ insert u S) (ij : G i j) :
      (c (g i) (g j) = A ∧ Same i j a u) ∨ (c (g i) (g j) = B ∧ Same i j b u) ∨
      (i ∈ S ∧ j ∈ S ∧ c (g i) (g j) = c (f i) (f j)) := by
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · exact (loop _ ij).elim
    · rw [sc]
      rcases one _ oj (sym _ _ ij) with h|h
      · exact .inl ⟨h.1,.inr ⟨rfl,h.2⟩⟩
      exact .inr (.inl ⟨h.1,.inr ⟨rfl,h.2⟩⟩)
    · rcases one _ oi ij with h|h
      · exact .inl ⟨h.1,.inl ⟨h.2,rfl⟩⟩
      exact .inr (.inl ⟨h.1,.inl ⟨h.2,rfl⟩⟩)
    exact .inr (.inr ⟨oi,oj,by rw [same _ oi,same _ oj]⟩)
  constructor
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · rfl
    · exact (free _ oj (eq.trans (same _ oj))).elim
    · exact (free _ oi (eq.symm.trans (same _ oi))).elim
    rw [same _ oi,same _ oj] at eq
    exact good.1 oi oj eq
  intro i hi j hj ij v hv w hw vw eq
  rcases cl _ hi _ hj ij with ⟨e,h⟩|⟨e,h⟩|⟨oi,oj,e⟩ <;>
    rcases cl _ hv _ hw vw with ⟨r,t⟩|⟨r,t⟩|⟨ov,ow,r⟩ <;> rw [e,r] at eq
  · exact chain h t
  · exact (diff eq).elim
  · exact ((safe _ ov _ ow).1 eq).elim
  · exact (diff eq.symm).elim
  · exact chain h t
  · exact ((safe _ ov _ ow).2 eq).elim
  · exact ((safe _ oi _ oj).1 eq.symm).elim
  · exact ((safe _ oi _ oj).2 eq.symm).elim
  exact good.2 i oi j oj ij v ov w ow vw eq

private theorem embed (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (h : Deep c d x d y) (live : c x y ≠ o) (size : S.card^2 + 1 ≤ d) :
    ∃ f, Good c G S f ∧ (∀ i ∈ S, ∀ j ∈ S, G i j → c (f i) (f j) ≠ o) ∧ f a = x ∧
      ∀ v ∈ S, a ≠ v → Deep c d x (d-S.card) (f v) := by
  have reduce {m n : ℕ} {v : V} (le : m ≤ n) (g : Deep c d x n v) : Deep c d x m v := by
    induction n,le using Nat.le_induction with
    | base => exact g
    | succ n _ ih => exact ih (descend g)
  induction p with
  | start b ne e =>
    have h1 := reduce (by omega : 1 ≤ d) h
    have xy : x ≠ y := h1.1
    let f (u : W) := if u = a then x else y
    refine ⟨f,⟨?_,?_⟩,?_,by simp [f],?_⟩
    · intro i hi j hj eq
      simp only [mem_coe,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only [f,if_true,ne,ne.symm,if_false,xy,xy.symm]
    · intro i hi j hj ij v hv w hw vw _
      simp only [mem_insert,mem_singleton] at hi hj hv hw
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first
        | exact (loop _ ij).elim
        | exact (loop _ vw).elim
        | simp [Same]
    · intro i hi j hj ij
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (loop _ ij).elim
      · simpa [f,ne.symm] using live
      · simpa [f,ne.symm,sc y x] using live
      exact (loop _ ij).elim
    intro v hv nv
    simp only [f,if_neg nv.symm]
    exact reduce (by omega) h
  | @add S b u p hb ne fresh adj ih =>
    rw [card_insert_of_not_mem fresh] at size ⊢
    obtain ⟨f,ok,clean,fa,pow⟩ := ih ((Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ _) _) 1).trans size)
    have sl : S.card < d := by nlinarith
    let F := (S ×ˢ S).image (fun e => c (f e.1) (f e.2))
    have cap : (insert o F).card ≤ d := (card_insert_le ..).trans
      ((Nat.add_le_add_right (card_image_le.trans (by rw [card_product,← sq]; exact Nat.pow_le_pow_left (Nat.le_succ _) 2)) 1).trans size)
    have old : Deep c d x (d-(S.card+1)+1) (f b) := by
      rw [show d-(S.card+1)+1 = d-S.card by omega]
      exact pow b hb ne
    obtain ⟨v,rv,_,diff,av,bv⟩ := old.2 (insert o F) cap
    simp only [mem_insert,not_or] at av bv
    have free (i) (hi : i ∈ S) (j) (hj : j ∈ S) : c x v ≠ c (f i) (f j) ∧ c (f b) v ≠ c (f i) (f j) := by
      have mem : c (f i) (f j) ∈ F := mem_image_of_mem (fun e => c (f e.1) (f e.2))
        (mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ S ×ˢ S)
      exact ⟨fun e => av.2 (e.symm ▸ mem),fun e => bv.2 (e.symm ▸ mem)⟩
    let g := Function.update f u v
    have same (i) (hi : i ∈ S) : g i = f i :=
      Function.update_of_ne (show i ≠ u from fun e => fresh (e ▸ hi)) _ _
    have a' : g a = x := (same a p.apex.1).trans fa
    have gu : g u = v := Function.update_self ..
    refine ⟨g,add_good sc sym loop fresh adj ok same ?_ ?_ ?_,?_,a',?_⟩
    · intro i hi eq
      exact (free _ p.apex.1 _ hi).1 (by rw [← eq,gu,fa])
    · rwa [a',same b hb,gu]
    · intro i hi j hj
      rw [a',gu,same b hb]
      exact free _ hi _ hj
    · have one (i) (hi : i ∈ S) (e : G i u) : c (g i) (g u) ≠ o := by
        rcases (adj i hi).mp e with rfl|rfl
        · rw [a',gu];exact av.1
        rw [same _ hb,gu];exact bv.1
      intro i hi j hj e
      rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
      · exact (loop _ e).elim
      · rw [sc];exact one j oj (sym _ _ e)
      · exact one i oi e
      rw [same _ oi,same _ oj]
      exact clean _ oi _ oj e
    intro i hi ni
    rcases mem_insert.mp hi with rfl|inS
    · rwa [gu]
    rw [same _ inS]
    exact reduce (by omega) (pow _ inS ni)


theorem liveTree [Fintype W] (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (h : Deep c d x (d+1) y)
    (size : (Fintype.card W)^2 + 1 ≤ d) (o : C) : Scar.Clean c o G := by
  obtain ⟨z,hz,_,_,live,_⟩ := h.2 {o} (by simp;omega)
  obtain ⟨f,ok,clean,_⟩ := embed sc sym loop p hz (show c x z ≠ o from by simpa using live)
    (by simpa)
  exact ⟨f,fun _ _ eq => ok.1 (mem_univ _) (mem_univ _) eq,
    fun i j e u v g => ok.2 i (mem_univ _) j (mem_univ _) e u (mem_univ _) v (mem_univ _) g,
    fun i j => clean i (mem_univ _) j (mem_univ _)⟩

theorem allCones [Fintype W] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) : ∃ R, Scar.Estimate G True R := by
  let d := (Fintype.card W)^2+1
  refine ⟨chargeC (d+1)+4*factor (d+1),?_⟩
  intro n k b A M c T B H _ norm cap _ bn cost _ extra bad
  obtain ⟨P⟩ := obstruction (c:=c) (d:=d) (by
    rintro ⟨x,y,h⟩
    exact bad (liveTree H.sym sym loop p h le_rfl none))
  exact limit H P norm (by simpa using card_le_univ T) bn cost (extra trivial).1 (extra trivial).2 cap

theorem branchLaw [Fintype W] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (size : 5 ≤ Fintype.card W)
    (test : Branching G univ a) : Skew.Law G Skew.short := by
  obtain ⟨_,rule⟩ := allCones sym loop p
  refine Skew.conclude loop (Scar.active sym p) rule Skew.short (fun _ _ _ => min_le_right ..)
    (fun _ _ _ _ => min_le_left ..) (fun _ _ _ => le_rfl) ?_
  obtain ⟨_,_,h⟩ := matching sym loop ((rooted sym loop).mp p).1 p.apex test
  filter_upwards [h,eventually_ge_atTop 65536] with k one hk
  intro m f t mp sk tk
  by_cases small : rate k ≤ Skew.scale k (m+f) t
  · obtain ⟨N,least,_,hi⟩ := one
    refine ⟨N,?_,by rw [Skew.short,min_eq_left small];norm_num [multiplier] at hi;exact hi⟩
    intro n hn w ws
    obtain ⟨c,sc,count,no⟩ := Damage.avoid_many mp least.1 n hn w ws
    exact ⟨c,⟨sc,count⟩,∅,∅,by simp,by simp,fun g => no (Link.copy g)⟩
  rw [Skew.short,min_eq_right (le_of_not_ge small)]
  have four := initial test
  obtain ⟨N,hN,hi⟩ := Skew.upper sym loop p four (Skew.cycle sym p.apex four) size hk mp sk tk
  exact ⟨N,hN,by linarith only [hi,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]⟩

end Rainbow.Bough
