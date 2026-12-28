import Rainbow.Decision
import Rainbow.ScarEstimate

namespace Rainbow.Scar
open Finset Canopy Gluing Hinge Book
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq C] {c : V → V → C} {a z i j b : V} {d q s : ℕ} {o : C}

def Guard (c : V → V → C) (o : C) (d : ℕ) : Prop :=
  ∃ a b i j e, Hub c d a ∧ Rich c d a b ∧ Rich c d a e ∧
    [c a e,c j e,c a b,c i b,c a i,c a j,c i j,o].Nodup

private lemma six (a b c d e f : C) : ({a,b,c,d,e,f} : Finset C).card ≤ 6 := by
  simpa using (List.toFinset_card_le [a,b,c,d,e,f])

private lemma finish (hub : Hub c d a) (h : [c a i,c a j,c i j,o].Nodup)
    (r : Rich c d a b) (dif : c a b ≠ c i b)
    (u : c a b ∉ ({c a i,c a j,c i j,o} : Finset C))
    (v : c i b ∉ ({c a i,c a j,c i j,o} : Finset C))
    (arm : Arm c d a j {c a b,c i b,c a i,c a j,c i j,o}) : Guard c o d := by
  obtain ⟨e,hs,t,l,m⟩ := arm
  refine ⟨a,b,i,j,e,hub,r,hs,?_⟩
  simp at h u v l m ⊢
  exact ⟨⟨t,l⟩,m,⟨dif,u⟩,v,h⟩

theorem linkArms (hub : Hub c d a) (p : Page c a z i) (q' : Page c a z j)
    (dis : Disjoint (inks c a z i) (inks c a z j))
    (f : Flexible c d a i (c z i)) (g : Flexible c d a j (c z j))
    (avoid : c i j ∉ inks c a z i) (avoid' : c i j ∉ inks c a z j)
    (ai : c a i ≠ o) (aj : c a j ≠ o) (zi : c z i ≠ o) (zj : c z j ≠ o)
    (ij : c i j ≠ o) : Guard c o d := by
  have dis' : c a i ≠ c a j ∧ c a i ≠ c z j ∧ c z i ≠ c a j ∧ c z i ≠ c z j := by
    simpa [inks,Finset.disjoint_left,and_assoc] using dis
  simp [inks] at avoid avoid'
  obtain ⟨u,v,w,t⟩ := dis'
  obtain ⟨b,r,dif,l,m⟩ := f {c a i,c a j,c i j,o,c z j}
    (by simpa using six (c a i) (c a j) (c i j) o (c z j) (c z j))
    (by simp [p.diff.symm,w,Ne.symm avoid.2,zi,t])
  simp at l m
  refine finish (a:=a) (i:=i) (j:=j) hub
    (by simp [u,Ne.symm avoid.1,Ne.symm avoid'.1,ai,aj,ij]) r dif
    (by simp [l.1,l.2.1,l.2.2.1,l.2.2.2.1]) (by simp [m.1,m.2.1,m.2.2.1,m.2.2.2.1])
    (g _ (six ..) ?_)
  simp [Ne.symm l.2.2.2.2,Ne.symm m.2.2.2.2,v.symm,q'.diff.symm,Ne.symm avoid'.2,zj]

private lemma deep_rich (h : Deep c (d+6) a 1 b) : Rich c d a b := by
  intro F size
  obtain ⟨v,hv,bv,diff,u,w⟩ := h.2 (insert (c a b) F) ((card_insert_le ..).trans (by omega))
  simp at u w
  exact ⟨v,⟨hv,bv,diff,u.1,w.1⟩,u.2,w.2⟩

private lemma deep_arm (h : Deep c (d+6) a 2 i) (F : Finset C) (hf : F.card ≤ 6) :
    Arm c d a i F := by
  obtain ⟨b,hb,_,dif,l,r⟩ := h.2 F (by omega)
  exact ⟨b,deep_rich hb,dif,l,r⟩


theorem fromDeep [Fintype C] (o : C) (h : Deep c (d+6) a (d+6+1) i) : Guard c o d := by
  classical
  have cut (m : ℕ) (le : 4 ≤ m) (x : Deep c (d+6) a m i) : Deep c (d+6) a 4 i := by
    induction m,le using Nat.le_induction with
    | base => exact x
    | succ m _ ih => exact ih (descend x)
  obtain ⟨x,hx,_,_,xo,_⟩ := (cut _ (by omega) h).2 {o} (by simp)
  change Deep c (d+6) a 3 x at hx
  obtain ⟨j,hj,_,dif,l,m⟩ := hx.2 {c a x,o}
    ((card_insert_le ..).trans (by simp))
  simp at l m xo
  obtain ⟨b,r,di,u,v⟩ := deep_arm (descend hx) {c a x,c a j,c x j,o}
    (by simpa using six (c a x) (c a j) (c x j) o o o)
  have hub : Hub c d a := by
    intro F sz
    obtain ⟨w,hw,_,_,l',_⟩ := (descend hx).2 F (by omega)
    exact ⟨w,l',deep_rich hw⟩
  exact finish (a:=a) (i:=x) (j:=j) hub
    (by simp [dif,Ne.symm l.1,Ne.symm m.1,xo,l.2,m.2]) r di u v (deep_arm hj _ (six ..))

theorem coverHoles [DecidableEq V] (T : V → Prop) (Z : V → Finset V) (hZ : ∀ i, T i → (Z i).card ≤ s) (f g : V → C) (r : ℕ)
    (D : V → Finset C) (short : ∀ v, T v → (D v).card ≤ r)
    (conflict : ∀ v, T v → ∀ w, T w → w ∉ Z v →
      f w ∉ insert (f v) (insert (g v) (D v)) →
      g w ∉ insert (f v) (insert (g v) (D v)) → f v ∈ D w ∨ g v ∈ D w) :
    ∃ (F : Finset C) (U : Finset V), F.card ≤ (r+1)*(r+2) ∧ U.card ≤ (r+1)*s ∧ ∀ v, T v → v ∉ U → f v ∈ F ∨ g v ∈ F := by
  classical
  induction r generalizing T D with
  | zero =>
    by_cases ex : ∃ v, T v
    · obtain ⟨v,hv⟩ := ex
      refine ⟨insert (f v) (insert (g v) (D v)),Z v,?_,by simpa using hZ v hv,?_⟩
      · have := short _ hv
        have := card_insert_le (f v) (insert (g v) (D v))
        have := card_insert_le (g v) (D v)
        omega
      intro w hw nz
      by_contra! no
      have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero (short _ hw))
      have := conflict v hv w hw nz no.1 no.2
      simp [e] at this
    exact ⟨∅,∅,by simp,by simp,fun w hw => (ex ⟨_,hw⟩).elim⟩
  | succ r ih =>
    by_cases ex : ∃ v, T v
    · obtain ⟨v,hv⟩ := ex
      let F := insert (f v) (insert (g v) (D v))
      let U (w : V) := T w ∧ f w ∉ F ∧ g w ∉ F ∧ w ∉ Z v
      let E (w : V) := D w \ F
      have small (w) (hw : U w) : (E w).card ≤ r := by
        have drop : E w ⊂ D w := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq => ?_⟩
          have loss {i} (h : i ∈ D w) (m : i ∈ F) : False :=
            (mem_sdiff.mp (show i ∈ E w by rwa [eq])).2 m
          rcases conflict v hv w hw.1 hw.2.2.2 hw.2.1 hw.2.2.1 with h|h
          · exact loss h (by simp [F])
          exact loss h (by simp [F])
        exact Nat.le_of_lt_succ ((card_lt_card drop).trans_le (short w hw.1))
      have cross (x) (hx : U x) (y) (hy : U y) (hz : y ∉ Z x)
          (a : f y ∉ insert (f x) (insert (g x) (E x)))
          (b : g y ∉ insert (f x) (insert (g x) (E x))) :
          f x ∈ E y ∨ g x ∈ E y := by
        have lift {i} (avoid : i ∉ F) (h : i ∉ insert (f x) (insert (g x) (E x))) :
            i ∉ insert (f x) (insert (g x) (D x)) := by
          simp only [mem_insert,not_or] at h ⊢
          exact ⟨h.1,h.2.1,fun m => h.2.2 (mem_sdiff.mpr ⟨m,avoid⟩)⟩
        exact (conflict _ hx.1 _ hy.1 hz (lift hy.2.1 a) (lift hy.2.2.1 b)).imp
          (fun h => mem_sdiff.mpr ⟨h,hx.2.1⟩) (fun h => mem_sdiff.mpr ⟨h,hx.2.2.1⟩)
      obtain ⟨L,K,sz,few,hit⟩ := ih U (fun x hx => hZ x hx.1) E small cross
      refine ⟨F ∪ L,Z v ∪ K,?_,?_,?_⟩
      · have bf : F.card ≤ r+3 := by
          have := short _ hv
          have := card_insert_le (f v) (insert (g v) (D v))
          have := card_insert_le (g v) (D v)
          unfold F
          omega
        exact (card_union_le ..).trans ((Nat.add_le_add bf sz).trans (by nlinarith))
      · exact (card_union_le ..).trans ((Nat.add_le_add (hZ v hv) few).trans (by ring_nf;exact le_rfl))
      intro w hw nz
      simp only [mem_union,not_or] at nz
      by_cases a : f w ∈ F
      · exact .inl (mem_union_left _ a)
      by_cases b : g w ∈ F
      · exact .inr (mem_union_left _ b)
      exact (hit w ⟨hw,a,b,nz.1⟩ nz.2).imp (mem_union_right _) (mem_union_right _)
    exact ⟨∅,∅,by simp,by simp,fun w hw => (ex ⟨_,hw⟩).elim⟩

private def Eligible (c : V → V → C) (d : ℕ) (a z i : V) :=
  Page c a z i ∧ Hub c d a ∧ Flexible c d a i (c z i)

private noncomputable def block (P : Barrier c q) (a z i : V) :=
  P.L a i ∪ P.L z i

private lemma see (P : Barrier c q) (p : Page c a z i) (r : Page c a z j)
    (ne : i ≠ j) (l : P.rank a i = P.rank a j) (t : P.rank z i = P.rank z j)
    (miss : c a j ∉ block P a z i) (miss' : c z j ∉ block P a z i) :
    c i j ∉ inks c a z j := by
  have h : c i j ∈ block P a z i := by
    rcases P.cover a i j p.xv r.xv ne l with e|e|e
    · exact (miss (mem_union_left _ e)).elim
    · exact mem_union_left _ e
    rcases P.cover z i j p.yv r.yv ne t with f|f|f
    · exact (miss' (mem_union_right _ f)).elim
    · exact mem_union_right _ f
    exact (r.diff (e.symm.trans f)).elim
  intro m
  simp only [inks,mem_insert,mem_singleton] at m
  exact m.elim (fun e => miss (e ▸ h)) (fun e => miss' (e ▸ h))


variable [DecidableEq V]
theorem flexibleCover (sc : ∀ u v, c u v = c v u) (bad : ¬ Guard c o d)
    (P : Barrier c q) (a z : V) (S : Finset V) (s : ℕ) :
    ∃ (L : Finset C) (U : Finset V), L.card ≤ allowance q ∧ U.card ≤ allowance q*s ∧
      ∀ i ∈ S, Page c a z i → (Hub c d a ∧ Flexible c d a i (c z i)) →
      c a i ≠ o → c z i ≠ o → (nbr c S {o} i).card ≤ s → i ∉ U → c a i ∈ L ∨ c z i ∈ L := by
  classical
  let rank (i : V) := (P.rank a i,P.rank z i)
  let T (b : Fin q × Fin q) (i : V) := Eligible c d a z i ∧ rank i = b ∧
    i ∈ S ∧ c a i ≠ o ∧ c z i ≠ o ∧ (nbr c S {o} i).card ≤ s
  have each (b) : ∃ (L : Finset C) (U : Finset V), L.card ≤ (q+q+1)*(q+q+2) ∧ U.card ≤ (q+q+1)*s ∧
      ∀ i, T b i → i ∉ U → c a i ∈ L ∨ c z i ∈ L := by
    refine coverHoles (T b) (nbr c S {o}) (fun _ h => h.2.2.2.2.2) _ _ (q+q) (block P a z)
      (fun i _ => (card_union_le ..).trans (Nat.add_le_add (P.bound ..) (P.bound ..))) ?_
    rintro i ⟨⟨p,f⟩,hi,_,ai,zi,_⟩ j ⟨⟨r,g⟩,hj,sj,aj,zj,_⟩ nz u v
    simp only [mem_insert,not_or] at u v
    have ne : i ≠ j := fun e => u.1 (by rw [e])
    obtain ⟨l,t⟩ := Prod.mk.inj (hi.trans hj.symm)
    by_contra! no
    apply bad
    refine linkArms f.1 p r ?_ f.2 g.2 ?_ (see P p r ne l t u.2.2 v.2.2)
      ai aj zi zj (fun h => nz (mem_nbr.mpr ⟨sj,ne,mem_singleton.mpr h⟩))
    · apply disjoint_left.mpr
      intro k hk hk'
      simp only [inks,mem_insert,mem_singleton] at hk hk'
      rcases hk with rfl|rfl <;> rcases hk' with e|e
      · exact u.1 e.symm
      · exact v.1 e.symm
      · exact u.2.1 e.symm
      exact v.2.1 e.symm
    rw [sc i j]
    exact see P r p ne.symm l.symm t.symm no.1 no.2

  choose L U h using each
  refine ⟨univ.biUnion L,univ.biUnion U,?_,?_,?_⟩
  · apply le_trans (card_biUnion_le_card_mul univ L _ (fun i _ => (h i).1))
    simp [allowance]
  · apply le_trans (card_biUnion_le_card_mul univ U _ (fun i _ => (h i).2.1))
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,allowance]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by omega : 0 < q+q+2)))).trans_eq (by ring)
  intro i si p f ai zi low miss
  exact ((h (rank i)).2.2 _ ⟨⟨p,f⟩,rfl,si,ai,zi,low⟩
    (fun e => miss (mem_biUnion.mpr ⟨_,mem_univ _,e⟩))).imp
    (fun e => mem_biUnion.mpr ⟨_,mem_univ _,e⟩) (fun e => mem_biUnion.mpr ⟨_,mem_univ _,e⟩)

noncomputable def span (d : ℕ) := 42+d+2*allowance (d+6+1)+2

theorem supply [Fintype C] (sc : ∀ u v, c u v = c v u) (bad : ¬ Guard c o d) (S : Finset V) :
    Supply c S o (span d) := by
  classical
  intro s
  obtain ⟨P⟩ := obstruction (c:=c) (d:=d+6) (by
    rintro ⟨x,y,h⟩
    exact bad (fromDeep o h))
  choose J hJ using incident sc d
  choose K U hK using fun x y => flexibleCover sc bad P x y S s
  have ls (a z : V) : ∃ L : Finset C, L.card ≤ span d ∧
      ∀ i ∈ S, a ≠ i → z ≠ i → (nbr c S {o} i).card ≤ s → i ∉ U a z ∪ U z a →
      c a i = c z i ∨ c a i ∈ L ∨ c z i ∈ L ∨ (c a z ∈ J a i ∧ c a z ∈ J z i) := by
    by_cases rich : Rich c d a z
    · let D := insert o (insert (c a z) (K a z ∪ K z a))
      refine ⟨D,?_,?_⟩
      · apply (card_insert_le ..).trans
        have sz := (card_union_le (K a z) (K z a)).trans (Nat.add_le_add (hK a z).1 (hK z a).1)
        exact (Nat.add_le_add_right (card_insert_le ..) 1).trans (by unfold span;omega)
      intro i si ai zi low miss
      by_cases diff : c a i = c z i
      · exact .inl diff
      by_cases l : c a i ∈ D
      · exact .inr (.inl l)
      by_cases r : c z i ∈ D
      · exact .inr (.inr (.inl r))
      simp only [D,mem_insert,mem_union,not_or] at l r miss
      have pg : Page c a z i := ⟨ai,zi,diff,l.2.1,r.2.1⟩
      refine .inr (.inr (.inr ⟨(hJ a i).2 _ rich pg (fun f =>
        ((hK a z).2.2 _ si pg f l.1 r.1 low miss.1).elim l.2.2.1 r.2.2.1),?_⟩))
      rw [sc a z]
      have rev := page_flip sc pg
      exact (hJ z i).2 _ (rich_flip sc rich) rev (fun f =>
        ((hK z a).2.2 _ si rev f r.1 l.1 low miss.2).elim r.2.2.2 l.2.2.2)
    unfold Rich at rich
    push_neg at rich
    obtain ⟨F,sz,h⟩ := rich
    refine ⟨insert (c a z) F,(card_insert_le ..).trans (by unfold span;omega),?_⟩
    intro i _ ai zi _ _
    by_contra! no
    simp only [mem_insert,not_or] at no
    exact no.2.2.1.2 (h i ⟨ai,zi,no.1,no.2.1.1,no.2.2.1.1⟩ no.2.1.2)
  choose L hL using ls
  refine ⟨L,J,fun x y => U x y ∪ U y x,fun x _ y _ => (hL x y).1,
    fun x _ i _ => (hJ x i).1.trans (by unfold span;omega),?_,
    fun x _ y _ v sv xv yv _ => (hL x y).2 v sv xv yv⟩
  intro x _ y _
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (hK x y).2.1 (hK y x).2.1).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold span;omega)

end Rainbow.Scar
