import Rainbow.SkewWall
/- R58 star extension with a late choice of a palette. Colour splitting
uses B2/R83 trim_capacity only after extending to the requested order. -/
open Finset
namespace Rainbow.Skew
open Cuts Realization Link Damage
open Canopy (Layers Grown Four)
set_option linter.unusedSectionVars false
variable {V W C : Type*} {c : V → V → C} {S : Finset V}

def Marked (c : V → V → C) (S : Finset V) (F : Finset C) :=
  ∃ l : Layers c S, ∃ j ∈ F, ∀ z, l.mark z = j

variable {F : Finset C}
lemma map_marked {f : W → W → C} {T : Finset W}
    (s : Marked c S F) (p : W → V) (maps : ∀ x ∈ T, p x ∈ S)
    (_inj : Set.InjOn p ↑T) (eq : ∀ x ∈ T, ∀ y ∈ T, f x y = c (p x) (p y)) :
    Marked f T F := by
  obtain ⟨l,j,hj,mark⟩ := s
  refine ⟨⟨l.level ∘ p,l.primary ∘ p,l.mark,l.right ∘ p,l.ink ∘ p,?_,?_⟩,j,hj,mark⟩
  · intro x hx y hy h
    rw [eq _ hx _ hy]
    exact l.outer _ (maps _ hx) _ (maps _ hy) h
  intro x hx y hy h
  rw [eq _ hx _ hy]
  exact l.inner _ (maps _ hx) _ (maps _ hy) h

lemma grow_marked [DecidableEq V] {f : V → V → C} {x : V} {i : C}
    (s : Marked c (S.erase x) F) (_sc : ∀ u v, f u v = f v u)
    (inside : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, f y z = c y z)
    (star : ∀ y ∈ S, f x y = i) : Marked f S F := by
  obtain ⟨l,j,hj,mark⟩ := s
  let r (y : V) := if y = x then 0 else l.level y + 1

  refine ⟨⟨r,Function.update l.primary x i,l.mark,fun y => y ≠ x ∧ l.right y,l.ink,?_,?_⟩,j,hj,mark⟩
  · intro y hy z hz h
    by_cases e : y = x
    · subst y;rw [Function.update_self];exact star _ hz
    by_cases g : z = x
    · simp [g,r] at h
    rw [inside _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩),Function.update_of_ne e]
    exact l.outer _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩) (by simpa [r,e,g] using h)
  intro y hy z hz h
  by_cases e : y = x
  · subst y
    have e' : z = x := by by_contra g; simp [r,g] at h
    subst z
    simp [star _ hy,r]
  by_cases g : z = x
  · simp [r,e,g] at h
  rw [inside _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩)]
  simpa [r,e,g,mark] using l.inner _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩)
    (by simpa [r,e,g] using h)


variable {k n q : ℕ} {X : Type*} [DecidableEq V] {w : Money k}

def Funded {V : Type*} [DecidableEq V] (S : Finset V) (w : Money k) (q : ℕ) :=
  ∃ (c : V → V → Fin k) (F : Finset (Fin k)), F.card = q ∧ (∀ x y, c x y = c y x) ∧
    (∀ j ∉ F, mass c S {j} = 2*w j) ∧ Marked c S F

private theorem rename_funded [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (card : S.card = Fintype.card X) (ok : Funded (V := X) univ w q) : Funded S w q := by
  let e : ↥S ≃ X := Fintype.equivOfCardEq (by simpa)
  obtain ⟨c,F,fq,sc,h,sh⟩ := ok
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  let p (x : V) := if hx : x ∈ S then e ⟨x,hx⟩ else a
  have read (x : V) (hx : x ∈ S) : p x = e ⟨x,hx⟩ := by simp [p,hx]
  have inj : Set.InjOn p ↑S := by
    intro x hx y hy eq
    rw [read x hx,read y hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  let f (x y : V) := c (p x) (p y)
  refine ⟨f,F,fq,fun _ _ => sc _ _,?_,map_marked sh p (fun _ _ => mem_univ _) inj
    (fun _ _ _ _ => rfl)⟩
  intro j hj
  rw [← h j hj,Book.mass_eq]
  have eq : mass f S {j} = ∑ x ∈ S, ∑ y ∈ S, Book.hits j f x y := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,Book.hits]
  rw [eq,← Finset.sum_attach,← Fintype.sum_equiv e
    (fun x => ∑ y, Book.hits j c (e x) y) (fun x => ∑ y, Book.hits j c x y) (fun _ => rfl)]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_attach]
  apply Fintype.sum_equiv e
  intro y
  simp only [Book.hits,f,read _ x.property,read _ y.property,ne_eq,e.injective.eq_iff,
    Subtype.val_inj]

private lemma grow_order {x : V} (hx : x ∈ S) (sn : (S.erase x).card = n)
    {i : Fin k} (hi : n ≤ w i) (old : Funded (S.erase x) (spend w i n) q) : Funded S w q := by
  obtain ⟨c,F,fq,sc,counts,sh⟩ := old
  let T := S.erase x
  let d := fun _ _ : V => i
  let g := glue T c d i
  have xy (z : V) : g x z = i := by simp [g,T,glue,d]
  have inside {y z : V} (hy : y ∈ T) (hz : z ∈ T) : g y z = c y z := by simp [g,glue,hy,hz]
  have sym : ∀ u v, g u v = g v u := glue_sym sc (fun _ _ => rfl) T i
  refine ⟨g,F,fq,sym,?_,grow_marked sh sym (fun _ hy _ hz => inside hy hz) (fun y _ => xy y)⟩
  intro j hj
  have a := glue_mass (A := T) (B := {x}) (by simp [T]) c d i j
  have he : T ∪ {x} = S := by
    have h : T ∪ {x} = insert x T := by ext y; simp [or_comm]
    rw [h]; exact insert_erase hx
  have he' : mass d {x} {j} = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    rintro ⟨u,v⟩ h
    obtain ⟨a',b',ne,_⟩ := mem_pairs.mp h
    exact ne ((mem_singleton.mp a').trans (mem_singleton.mp b').symm)
  change mass (glue T c d i) S {j} = _
  rw [he,he',card_singleton,mul_one,show T.card = n from sn,counts j hj] at a
  have := refund hi j
  omega

private theorem on_set [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Funded (V := X) univ w q)
    (hn : Fintype.card X ≤ n) (sn : S.card = n) (ws : (∑ i,w i) = edges n) : Funded S w q := by
  induction n, hn using Nat.le_induction generalizing S w with
  | base => exact rename_funded pos sn (base w ws)
  | succ n hn ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have m : 2*k < n := by omega
    rw [stepEdges] at ws
    have z : k*n < ∑ i, w i := by nlinarith [twice n]
    obtain ⟨i,hi⟩ := afford z
    have e : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have l' : n ≤ w i := by omega
    exact grow_order hx e l' (ih e (by have := spent l'; omega))

/-- A construction at one sufficiently large order works for every larger order. -/
theorem growAll {X : Type*} [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Funded (V := X) univ w q)
    (hn : Fintype.card X ≤ n) (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    Funded (V := Fin n) univ w q := by
  have pos := lt_trans (Nat.mul_pos (by decide : 0 < 2) hk) big
  exact on_set pos big base hn (by simp) hw




private theorem top_mass (w : Fin k → ℕ) (few : q ≤ k) :
    ∃ F : Finset (Fin k), F.card = q ∧ q*(∑ i, w i) ≤ k*∑ i ∈ F, w i := by
  have pick : ∃ F : Finset (Fin k), F.card = q ∧ ∀ i ∈ F, ∀ j ∉ F, w j ≤ w i := by
    induction q with
    | zero => exact ⟨∅,by simp⟩
    | succ q ih =>
      obtain ⟨F,sz,best⟩ := ih (by omega)
      have pos : 0 < Fᶜ.card := by rw [card_compl,Fintype.card_fin,sz]; omega
      obtain ⟨x,hx,top⟩ := exists_max_image Fᶜ w (card_pos.mp pos)
      refine ⟨insert x F,by rw [card_insert_of_not_mem (mem_compl.mp hx),sz],?_⟩
      intro i hi j hj
      have out : j ∉ F := fun h => hj (mem_insert_of_mem h)
      rcases mem_insert.mp hi with rfl|h
      · exact top _ (mem_compl.mpr out)
      exact best i h j out
  obtain ⟨F,sz,best⟩ := pick
  refine ⟨F,sz,?_⟩
  have tail : q*(∑ i ∈ Fᶜ, w i) ≤ (k-q)*∑ i ∈ F, w i := by
    have ct : Fᶜ.card = k-q := by rw [card_compl,Fintype.card_fin,sz]
    rw [mul_sum,← ct,← sz]
    apply Book.times
    exact fun j hj => Book.below F _ (fun i hi => best i hi j (mem_compl.mp hj))
  rw [← sum_add_sum_compl F w,mul_add]
  refine (Nat.add_le_add_left tail _).trans ?_
  rw [← add_mul,Nat.add_sub_of_le few]


variable {g r : ℕ}

theorem funded_base (hk : 1 ≤ k) (hr : r ≤ k) (enough : 128*k ≤ g*r)
    (pos : 1 ≤ q) (small : q ≤ k)
    (reserve : k * (g * edges (2*r)) ≤ q * edges (Fintype.card (Space g k r)))
    (w : Money k) (sum : (∑ i,w i) = edges (Fintype.card (Space g k r))) :
    Funded (V := Space g k r) univ w q := by
  obtain ⟨F,sz,top⟩ := top_mass w small
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < F.card by omega)
  let v (i : Fin k) := if i ∈ F then (if i = j then ∑ x ∈ F,w x else 0) else w i
  have keep (i) (hi : i ∉ F) : v i = w i := if_neg hi
  have bill : (∑ i,v i) = edges (Fintype.card (Space g k r)) := by
    rw [← sum,← sum_add_sum_compl F v,← sum_add_sum_compl F w]
    apply congrArg₂ Nat.add
    · have each : (∑ i ∈ F, v i) = ∑ i ∈ F, if i = j then (∑ x ∈ F, w x) else 0 :=
        sum_congr rfl fun i hi => by simp only [v,hi,if_true]
      rw [each];simp [hj]
    exact sum_congr rfl fun i hi => keep _ (mem_compl.mp hi)
  rw [sum] at top
  have available : g*edges (2*r) ≤ v j := by
    simp only [v,hj,if_true]
    exact Nat.le_of_mul_le_mul_left (reserve.trans top) hk
  obtain ⟨a,sc,mt,L,mark⟩ := fixedMark hk hr enough v bill j available
  exact ⟨a,F,sz,sc,fun i hi => by rw [mt,keep _ hi],L,j,hj,mark⟩

private theorem trim_capacity {V : Type*} [DecidableEq V] (hk : 1 ≤ k)
    (U : Finset V) (w : Fin k → ℕ) (ws : (∑ i, w i) = U.card)
    (F : Finset (Fin k)) (h : V → Fin k)
    (cap : ∀ i ∉ F, w i ≤ (U.filter fun p => h p = i).card) :
    ∃ g : V → Fin k, (∀ i, (U.filter fun p => g p = i).card = w i) ∧
      ∀ p ∈ U, g p ∉ F → g p = h p := by
  have pick (i : Fin k) : ∃ T ⊆ U.filter (fun p => h p = i),
      T.card = if i ∈ F then 0 else w i := by
    apply exists_subset_card_eq
    split
    · exact Nat.zero_le _
    exact cap i ‹i ∉ F›
  choose T sub cnt using pick
  let X := U.filter fun p => p ∈ T (h p)
  have xu : X ⊆ U := filter_subset _ _
  have piece (i : Fin k) : X.filter (fun p => h p = i) = T i := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact b ▸ (mem_filter.mp a).2
    intro hp
    obtain ⟨a,b⟩ := mem_filter.mp (sub i hp)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by rwa [b]⟩,b⟩
  have cx : X.card + ∑ i ∈ F, w i = U.card := by
    have fibers := sum_card_fiberwise_eq_card_filter X univ h
    simp [piece,cnt] at fibers
    rw [← fibers,← ws]
    rw [show (∑ i ∈ F, w i) = ∑ i, if i ∈ F then w i else 0 by
      rw [← sum_filter]
      simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ F <;> simp [hi]
  obtain ⟨e,he⟩ := allocate ⟨0,hk⟩ w F (U \ X) (by rw [card_sdiff xu]; omega)
  let g := fun p => if p ∈ X then h p else e p
  refine ⟨g,fun i => ?_,fun p hp ng => ?_⟩
  · have a : X.filter (fun p => g p = i) = X.filter (fun p => h p = i) := by
      apply filter_congr
      intro p hp
      simp [g,hp]
    have b : (U \ X).filter (fun p => g p = i) = (U \ X).filter (fun p => e p = i) := by
      apply filter_congr
      intro p hp
      simp [g,(mem_sdiff.mp hp).2]
    rw [← union_sdiff_of_subset xu,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff),a,b,piece,cnt,he]
    by_cases hi : i ∈ F <;> simp [hi]
  · by_cases a : p ∈ X
    · exact if_pos a
    have hz : e p ∉ F := by simpa [g,a] using ng
    have emp : (U \ X).filter (fun t => e t = e p) = ∅ :=
      card_eq_zero.mp ((he _).trans (if_neg hz))
    exact (filter_eq_empty_iff.mp emp (mem_sdiff.mpr ⟨hp,a⟩) rfl).elim


theorem splitLabels (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (F : Finset (Fin k)) (a : Fin n → Fin n → Fin k) (sa : ∀ x y, a x y = a y x)
    (mt : ∀ i ∉ F, mass a univ {i} = 2*w i) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ x y, x ≠ y → c x y ∉ F → c x y = a x y := by
  let U := ((univ : Finset (Fin n)) ×ˢ univ).filter fun p => p.1 < p.2
  let P := (univ : Finset (Fin n)).offDiag
  have count : U.card = n.choose 2 := by
    have ht : P.card = 2*(P.filter (fun p => p.1 < p.2)).card := upper_half P (by
      intro x y hp
      have ne := (mem_offDiag.mp hp).2.2
      exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne.symm⟩,ne⟩)
    have eq : P.filter (fun p => p.1 < p.2) = U := by
      ext ⟨x,y⟩
      simp [U,P,and_iff_right_of_imp (fun a : x < y => a.ne)]
    rw [eq] at ht
    unfold P at ht
    rw [offDiag_card,card_univ,Fintype.card_fin] at ht
    rw [Nat.choose_two_right,Nat.mul_sub,mul_one,ht,Nat.mul_div_cancel_left _ (by decide)]

  have cap (i : Fin k) (hi : i ∉ F) :
      w i ≤ (U.filter fun p => a p.1 p.2 = i).card := by
    have h : ∀ x y, (x,y) ∈ pairs a univ {i} → (y,x) ∈ pairs a univ {i} ∧ x ≠ y := by
      intro x y he
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
      exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sa]⟩,hn⟩
    have he : (pairs a univ {i}).filter (fun p => p.1 < p.2) = U.filter (fun p => a p.1 p.2 = i) := by
      ext ⟨x,y⟩
      by_cases hxy : x < y
      · simp [U,hxy,hxy.ne]
      simp [U,hxy]
    have u := mt i hi
    rw [mass,upper_half _ h,he] at u
    omega
  obtain ⟨g,hg,own⟩ := trim_capacity hk U w (ws.trans count.symm) F (fun p => a p.1 p.2) cap
  let c : Fin n → Fin n → Fin k := fun x y => g (min x y,max x y)
  have sym (x y : Fin n) : c x y = c y x := by unfold c; rw [min_comm,max_comm]
  refine ⟨c,⟨sym,fun i => ?_⟩,?_⟩
  · have h : ∀ x y, (x,y) ∈ pairs c univ {i} → (y,x) ∈ pairs c univ {i} ∧ x ≠ y := by
      intro x y he
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
      exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sym]⟩,hn⟩
    have he : (pairs c univ {i}).filter (fun p => p.1 < p.2) = U.filter (fun p => g p = i) := by
      ext ⟨x,y⟩
      by_cases hxy : x < y
      · simp [U,c,hxy,hxy.ne,min_eq_left hxy.le,max_eq_right hxy.le]
      simp [U,hxy]
    rw [mass,upper_half _ h,he,hg]

  intro x y ne live
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [c,min_eq_left h.le,max_eq_right h.le] at live ⊢
    exact own (x,y) (by simp [U,h]) live
  simp only [c,min_eq_right h.le,max_eq_left h.le] at live ⊢
  rw [sa]
  exact own (y,x) (by simp [U,h]) live

theorem wall [Fintype W] [DecidableEq W] {G : W → W → Prop} {a : W}
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (test : ∃ i j p q, Four G univ a i j p q)
    (hk : 1 ≤ k) (hr : r ≤ k) (enough : 128*k ≤ g*r)
    (pos : 1 ≤ q) (small : q ≤ k)
    (reserve : k * (g * edges (2*r)) ≤ q * edges (Fintype.card (Space g k r)))
    (big : 2*k < Fintype.card (Space g k r)) (size : Fintype.card (Space g k r) ≤ n)
    (w : Fin k → ℕ) (ws : (∑ i,w i) = n.choose 2) :
    ∃ F : Finset (Fin k), F.card = q ∧ ∃ c : Fin n → Fin n → Fin k,
      Matches w c ∧ ¬ Protected c univ F G := by
  obtain ⟨b,F,fq,sc,mt,l,j,hj,mark⟩ :=
    growAll hk big (funded_base hk hr enough pos small reserve) size w ws
  obtain ⟨c,mc,agree⟩ := splitLabels hk w ws F b sc mt
  exact ⟨F,fq,c,mc,noMarked l mark sc agree hj sym loop p test⟩

end Rainbow.Skew
