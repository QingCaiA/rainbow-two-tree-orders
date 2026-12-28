import Rainbow.BoughLaw
import Rainbow.SmallB2

noncomputable section
namespace Rainbow.Skew
open Finset Filter Canopy Damage SmallTrees

theorem treeLaw {W : Type*} [Fintype W] [DecidableEq W]
    {G : W → W → Prop} {a : W}
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G univ) (ap : Apex G univ a) (size : 5 ≤ Fintype.card W)
    (test : ∃ i j p q, Four G univ a i j p q) :
    (Bottleneck G univ a ∧ Law G scale) ∨ (Branching G univ a ∧ Law G short) := by
  have p := (rooted sym loop).mpr ⟨tree,ap⟩
  by_cases h : Branching G univ a
  · exact .inr ⟨h,Bough.branchLaw sym loop p size h⟩
  have j := bottleneck sym h
  exact .inl ⟨j,commonEdgeLaw sym loop p size test j⟩

/-- Universal vertex 2. Deleting it leaves 0-1-3-4. -/
theorem gemEdges (x y : Fin 5) : Gem.square 5 x y ↔
    x ≠ y ∧ (x=2 ∨ y=2 ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) ∨
      (x=1 ∧ y=3) ∨ (x=3 ∧ y=1) ∨ (x=3 ∧ y=4) ∨ (x=4 ∧ y=3)) := by
  revert x y
  unfold Gem.square
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem gemShape :
    Grown (Gem.square 5) 2 univ ∧
    (∃ i j p q, Four (Gem.square 5) univ 2 i j p q) ∧
    Bottleneck (Gem.square 5) univ 2 := by
  have sym : ∀ x y, Gem.square 5 x y → Gem.square 5 y x :=
    fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  have loop : ∀ x, ¬ Gem.square 5 x x := fun _ h => h.1 rfl
  refine ⟨(rooted sym loop).mpr ⟨square_twoTree 5 (by decide),mem_univ _,
    fun y _ ne => (gemEdges ..).mpr ⟨ne,.inl rfl⟩⟩,⟨0,1,3,4,?_⟩,
    .inr ⟨1,3,by simp [BaseVertex],by simp [BaseVertex],by unfold Gem.square;decide +kernel,?_,?_,?_⟩⟩
  · constructor <;> simp [BaseVertex,Gem.square] <;> decide +kernel
  · intro _ x y hx hy h g u v
    simp only [BaseVertex,gemEdges] at hx hy h g
    omega
  · intro _ x y hx hy h g u v
    simp only [BaseVertex,gemEdges] at hx hy h g
    omega
  intro x y z w a
  obtain ⟨i,j,p,q,d,e,f,g⟩ := a
  simp [BaseVertex,Miss] at i j p q d ⊢
  simp only [Gem.square] at e f g
  omega

theorem gemLaw : Law (Gem.square 5) scale := by
  obtain ⟨p,test,b⟩ := gemShape
  exact commonEdgeLaw (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩)
    (fun _ h => h.1 rfl) p (by simp) test b

theorem slice (q : ℕ) (hp : 1 ≤ q) : scale (q^12) (q^3) 0 ≤ (q:ℝ)^15 := by
  apply min_le_of_left_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [cube,div_le_iff₀ (by positivity : (0:ℝ)< ↑(q^3))]
  push_cast
  exact le_of_eq (by ring)

/-- Uniform in the split even on the counterexample sequence. -/
theorem separation (A : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ m f : ℕ, 1 ≤ m → m+f = q^3 →
      A * thresholdB (Gem.square 5) m (q^12) 0 f < thresholdB (Book.adj 3) m (q^12) 0 f ∧
      (A:ℝ) * thresholdB (Gem.square 5) m (q^12) 0 f < scaleB (q^12) (m+f) 0 := by
  obtain ⟨J,_,gem⟩ := gemLaw
  obtain ⟨L,lp,bk⟩ := Book.bookLaw 3 le_rfl
  obtain ⟨K,h⟩ := eventually_atTop.1 (gem.and bk)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop ((2*J)^4),
    eventually_ge_atTop ((2*L)^2),eventually_gt_atTop (A*3145729*L),
    eventually_ge_atTop 1] with q qk a b t hp
  intro m f mp split
  obtain ⟨u,v⟩ := h (q^12) (qk.trans (Nat.le_self_pow (by decide) q))
  have wide (e : ℕ) (he : e ≤ q) : (m+f)*e ≤ q^12 := by
    rw [split]
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by decide)
  have small (e : ℕ) (he : e ≤ q) : max 1 0*e ≤ q^12 := by
    simpa using he.trans (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) _)
  have g := (u m f 0 mp (wide _ a) (small _ a)).2.2.1
  have r := (v m f 0 mp (wide _ b) (small _ b)).2.1
  have target : (A:ℝ)*thresholdB (Gem.square 5) m (q^12) 0 f < scaleB (q^12) (m+f) 0 / L := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg A))
    rw [split]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (slice q hp) (by norm_num : (0:ℝ) ≤ 3145729)) (Nat.cast_nonneg A))
    rw [lt_div_iff₀ (by exact_mod_cast lp : (0:ℝ)<L)]
    apply lt_of_lt_of_le _ (floorPower q hp)
    have a' : A*(3145729*q^15)*L < q^16 := by
      linarith only [Nat.mul_lt_mul_of_pos_right t (Nat.pow_pos hp : 0<q^15)]
    exact_mod_cast a'
  refine ⟨by exact_mod_cast (target.trans r),target.trans_le ?_⟩
  rw [split]
  exact div_le_self ((by positivity : 0 ≤ (q:ℝ)^16).trans (floorPower q hp)) (by exact_mod_cast lp)

theorem refute : ¬TriLaw (Gem.square 5) := by
  rintro ⟨J,jp0,old⟩
  obtain ⟨K,h⟩ := eventually_atTop.1 old
  obtain ⟨q,x,y,z,p⟩ := ((separation J).and ((eventually_ge_atTop K).and
    ((eventually_ge_atTop ((2*J)^2)).and (eventually_ge_atTop 1)))).exists
  have le : (q^3+0)*(2*J)^2 ≤ q^12 := by
    rw [add_zero]
    apply (Nat.mul_le_mul_left _ z).trans
    rw [←pow_succ]
    exact Nat.pow_le_pow_right p (by decide)
  have cut : max 1 0*(2*J)^2 ≤ q^12 := by
    simpa using z.trans (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) _)
  have m : 1 ≤ q^3 := Nat.pow_pos p
  have g := (h (q^12) (y.trans (Nat.le_self_pow (by decide) q)) _ _ _ m le cut).2.1
  have no := (x (q^3) 0 m (by simp)).2
  have jp : (0:ℝ) < J := by exact_mod_cast jp0
  linarith only [no,(div_lt_iff₀ jp).mp g]

end Rainbow.Skew

/- Relabelling an existing book uses the actual many-copy predicate.
The structural portion is adapted from R58 Shape. -/
namespace Rainbow.ApexLaw
open Finset Canopy SmallTrees Damage Link
open scoped Classical
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W} {a i : W}

private lemma connected (p : Grown G a S) (P : W → Prop)
    (hi : BaseVertex S a i) (init : P i)
    (sym : ∀ x y, G x y → G y x)
    (step : ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y → P x → P y)
    (z : W) (hz : BaseVertex S a z) : P z := by
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ S) (nx : a ≠ x) (ny : a ≠ y)
      (e : G x y) : P x = P y :=
    propext ⟨step x y ⟨hx,nx⟩ ⟨hy,ny⟩ e,step y x ⟨hy,ny⟩ ⟨hx,nx⟩ (sym _ _ e)⟩
  obtain ⟨_,_,_,h⟩ := p.constant P eq
  rw [h z hz.1 hz.2,← h i hi.1 hi.2]
  exact init

private lemma star (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (none : ¬ ∃ u v w t, Four G S a u v w t) :
    StarBase G S a := by
  induction p with
  | start b ne e =>
    refine ⟨b,⟨by simp,ne⟩,fun x _ hx _ _ => .inl ?_⟩
    exact mem_singleton.mp ((mem_insert.mp hx.1).resolve_left (Ne.symm hx.2))
  | @add S b u p hb ne fresh adj ih =>
    have nx (v) (hv : v ∈ S) : v ≠ u := fun e => fresh (e ▸ hv)
    have up {v} (hv : BaseVertex S a v) : BaseVertex (insert u S) a v :=
      ⟨mem_insert_of_mem hv.1,hv.2⟩
    obtain ⟨c,hc,all⟩ := ih (by
      rintro ⟨i,j,k,l,h⟩
      exact none ⟨i,j,k,l,up h.first,up h.second,up h.third,up h.last,h.distinct,h.e,h.f,h.g⟩)
    have hu : BaseVertex (insert u S) a u := ⟨mem_insert_self ..,nx _ p.apex.1⟩
    have bb : BaseVertex S a b := ⟨hb,ne⟩
    have bu := (adj b hb).mpr (.inr rfl)
    have near (v) (hv : BaseVertex S a v) : v=c ∨ G c v := by
      apply connected p (fun v => v=c ∨ G c v) hc (.inl rfl) sym _ v hv
      intro x y hx hy xy _
      rcases all x y hx hy xy with rfl|e
      · exact .inr xy
      exact .inl e
    have only (v) (hv : BaseVertex S a v) (nb : v ≠ b) (bc : b ≠ c) : v = c := by
      by_contra h
      have vc := sym _ _ ((near v hv).resolve_left h)
      have cb := (near b bb).resolve_left bc
      have nd : [v,c,b,u].Nodup := by
        simp [h,nb,nx _ hv.1,nx _ hc.1,nx _ hb,Ne.symm bc]
      exact none ⟨v,c,b,u,up hv,up hc,up bb,hu,nd,vc,cb,bu⟩
    refine ⟨b,up bb,fun x y hx hy xy => ?_⟩
    rcases mem_insert.mp hx.1 with rfl|sx <;> rcases mem_insert.mp hy.1 with rfl|sy
    · exact (loop _ xy).elim
    · exact .inr (((adj _ sy).mp (sym _ _ xy)).resolve_left (Ne.symm hy.2))
    · exact .inl (((adj _ sx).mp xy).resolve_left (Ne.symm hx.2))
    by_cases bc : b = c
    · rw [bc]
      exact all x y ⟨sx,hx.2⟩ ⟨sy,hy.2⟩ xy
    by_contra! h
    have e1 := only x ⟨sx,hx.2⟩ h.1 bc
    have e2 := only y ⟨sy,hy.2⟩ h.2 bc
    rw [e1,e2] at xy
    exact loop c xy


theorem bookLabels [Fintype W] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (size : 5 ≤ Fintype.card W)
    (none' : ¬ ∃ u v w t, Four G univ a u v w t) :
    ∃ h : ℕ, 3 ≤ h ∧ Iso G (Book.adj h) := by
  obtain ⟨b,hb,all⟩ := star sym loop p none'
  have ab := hb.2
  let U := (univ : Finset W) \ {a,b}
  have sub : ({a,b} : Finset W) ⊆ univ := subset_univ _
  have card : U.card+2 = Fintype.card W := by
    simpa [U,ab] using card_sdiff_add_card_eq_card sub
  let h := U.card
  let e : Fin h ≃ ↥U := Fintype.equivOfCardEq (by simp [h])
  let v (i : Fin h) := (e i).val
  have good (i : Fin h) : v i ≠ a ∧ v i ≠ b := by
    have u : v i ∉ ({a,b}:Finset W) := (mem_sdiff.mp (e i).property).2
    simpa only [mem_insert,mem_singleton,not_or] using u
  have near (i : Fin h) : G b (v i) := by
    have bv : BaseVertex univ a (v i) := ⟨mem_univ _,(good i).1.symm⟩
    have t := connected p (fun x => x=b ∨ G b x) hb (.inl rfl) sym (by
      intro x y hx hy xy _
      rcases all x y hx hy xy with rfl|z
      · exact .inr xy
      exact .inl z) _ bv
    exact t.resolve_left (good i).2
  let f : Book.Node h → W := Option.rec (motive:=fun _ => W) a
    (Option.rec (motive:=fun _ => W) b v)
  have inj : Function.Injective f := by
    rintro (_|(_|i)) (_|(_|j)) u
    · rfl
    · exact (ab u).elim
    · exact ((good j).1 u.symm).elim
    · exact (ab u.symm).elim
    · rfl
    · exact ((good j).2 u.symm).elim
    · exact ((good i).1 u).elim
    · exact ((good i).2 u).elim
    exact congrArg some (congrArg some (e.injective (Subtype.ext u)))
  have sur : Function.Surjective f := by
    intro x
    by_cases ax : x=a
    · exact ⟨none,ax.symm⟩
    by_cases bx : x=b
    · exact ⟨some none,bx.symm⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨x,by simp [U,ax,bx]⟩
    exact ⟨some (some i),congrArg Subtype.val hi⟩
  have fwd (x y : Book.Node h) (xy : Book.arc x y) : G (f x) (f y) := by
    rcases xy with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact p.apex.2 _ hb.1 ab
    · exact p.apex.2 _ (mem_univ _) (good i).1.symm
    exact near i
  refine ⟨h,by unfold h;omega,Equiv.ofBijective f ⟨inj,sur⟩,?_⟩
  intro x y
  change Book.adj h x y ↔ G (f x) (f y)
  constructor
  · exact fun xy => xy.elim (fwd x y) (fun g => sym _ _ (fwd y x g))
  intro xy
  rcases x with _|(_|i) <;> rcases y with _|(_|j)
  · exact (loop _ xy).elim
  · exact .inl (.inl ⟨rfl,rfl⟩)
  · exact .inl (.inr (.inl ⟨j,rfl,rfl⟩))
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact (loop _ xy).elim
  · exact .inl (.inr (.inr ⟨j,rfl,rfl⟩))
  · exact .inr (.inr (.inl ⟨i,rfl,rfl⟩))
  · exact .inr (.inr (.inr ⟨i,rfl,rfl⟩))
  exact ((all (v i) (v j) ⟨mem_univ _,(good i).1.symm⟩ ⟨mem_univ _,(good j).1.symm⟩ xy).elim
    (good i).2 (good j).2).elim

lemma pull {A V C : Type*} {H : A → A → Prop} {c : V → V → C} {T : Finset V}
    {F : Finset C} {m : ℕ} (e : A → W) (inj : Function.Injective e)
    (keep : ∀ x y, H x y → G (e x) (e y))
    (h : Protected c T F (many G m)) : Protected c T F (many H m) := by
  obtain ⟨g,gi,stay,uniq,live⟩ := h
  let r (x : Fin m × A) := (x.1,e x.2)
  have ri : Function.Injective r := fun _ _ h => Prod.ext (Prod.mk.inj h).1 (inj (Prod.mk.inj h).2)
  have step (x y) (h : many H m x y) : many G m (r x) (r y) := ⟨h.1,keep _ _ h.2⟩
  refine ⟨g ∘ r,gi.comp ri,fun _ => stay _,?_,fun x y xy => live _ _ (step _ _ xy)⟩
  intro x y xy i j ij eq
  exact (uniq _ _ (step _ _ xy) _ _ (step _ _ ij) eq).imp
    (fun z => ⟨ri z.1,ri z.2⟩) (fun z => ⟨ri z.1,ri z.2⟩)

theorem transport {A : Type*} {H : A → A → Prop} (iso : Iso G H)
    (law : TriLaw H) : TriLaw G := by
  obtain ⟨e,eq⟩ := iso
  have same : Damage.Budget G = Damage.Budget H := by
    have h {V C : Type} (c : V → V → C) (T : Finset V) (F : Finset C) (m : ℕ) :
        Protected c T F (many G m) ↔ Protected c T F (many H m) := by
      refine ⟨pull e e.injective (fun x y => (eq x y).mp),pull e.symm e.symm.injective ?_⟩
      intro x y g
      exact (eq ..).mpr (by simpa)
    unfold Damage.Budget
    funext m k t f N
    simp only [h]
  unfold TriLaw thresholdB
  unfold TriLaw thresholdB at law
  rw [same]
  exact law

theorem classification [Fintype W] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G univ) (ap : Apex G univ a) (size : 5 ≤ Fintype.card W) :
    ((¬ ∃ i j u v, Four G univ a i j u v) ∧ (∃ h : ℕ, 3 ≤ h ∧ Iso G (Book.adj h)) ∧ TriLaw G) ∨
    ((∃ i j u v, Four G univ a i j u v) ∧ Bottleneck G univ a ∧ Skew.Law G Skew.scale) ∨
    (Branching G univ a ∧ Skew.Law G Skew.short) := by
  by_cases ex : ∃ i j u v, Four G univ a i j u v
  · exact .inr ((Skew.treeLaw sym loop tree ap size ex).imp_left (fun h => ⟨ex,h⟩))
  obtain ⟨h,h3,iso⟩ := bookLabels sym loop ((rooted sym loop).mpr ⟨tree,ap⟩) size ex
  exact .inl ⟨ex,⟨h,h3,iso⟩,transport iso (Book.bookLaw h h3)⟩

end Rainbow.ApexLaw
