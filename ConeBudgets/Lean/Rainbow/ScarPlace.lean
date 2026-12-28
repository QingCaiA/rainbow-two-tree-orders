import Rainbow.ScarGuard
import Rainbow.Model

namespace Rainbow.Scar
open Finset Gluing Filter
set_option linter.unusedSectionVars false
variable {W V C : Type*} [DecidableEq W]

inductive Recipe (a : W) : Finset W → Finset W → Finset (W × W) → Prop
  | start : Recipe a ∅ {a} ∅
  | turn (b i j : W) (distinct : [a,b,i,j].Nodup) :
      Recipe a {b} {a,b,i,j} {(a,b),(i,b),(a,i),(a,j),(i,j)}
  | seed (b i j e : W) (distinct : [a,b,i,j,e].Nodup) :
      Recipe a {b,e} {a,b,i,j,e} {(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)}
  | spine {R X E} (old : Recipe a R X E) {u : W} (fresh : u ∉ X) :
      Recipe a (insert u R) (insert u X) (insert (a,u) E)
  | page {R X E} (old : Recipe a R X E) {b u : W} (marked : b ∈ R) (fresh : u ∉ X) :
      Recipe a R (insert u X) (insert (a,u) (insert (b,u) E))

variable {a b i j e : W} {R X : Finset W} {E : Finset (W × W)} {c : V → V → C} {d : ℕ}

lemma info (p : Recipe a R X E) :
    a ∈ X ∧ R ⊆ X ∧ ∀ u ∈ E, u.1 ∈ X ∧ u.2 ∈ X := by
  induction p with
  | start => simp
  | turn b i j _ => simp
  | seed b i j e _ => simp [Finset.subset_iff]
  | spine old _ ih =>
    refine ⟨mem_insert_of_mem ih.1, insert_subset_insert _ ih.2.1,?_⟩
    intro e h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩
  | page old marked _ ih =>
    refine ⟨mem_insert_of_mem ih.1,ih.2.1.trans (subset_insert ..),?_⟩
    intro t h
    simp only [mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2.1 marked),mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩

private lemma distinct_image {A B : Type*} [DecidableEq A] (l : List A) (f : A → B)
    (h : (l.map f).Nodup) : Set.InjOn f ↑l.toFinset := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    have diff (x : A) (hx : x ∈ l) : f u ≠ f x :=
      fun e => h.1 (List.mem_map.mpr ⟨_,hx,e.symm⟩)
    intro x hx y hy eq
    simp only [mem_coe,List.mem_toFinset,List.mem_cons] at hx hy
    rcases hx with rfl|ox <;> rcases hy with rfl|oy
    · rfl
    · exact (diff y oy eq).elim
    · exact (diff x ox eq.symm).elim
    exact ih h.2 (List.mem_toFinset.mpr ox) (List.mem_toFinset.mpr oy) eq

private lemma vertices (sc : ∀ x y, c x y = c y x) {x y s t z : V}
    (h : [c x z,c t z,c x y,c s y,c x s,c x t,c s t].Nodup) :
    [x,y,s,t,z].Nodup := by
  simp at h ⊢
  obtain ⟨⟨_,zy,_,zs,zt,_⟩,⟨_,_,_,et,_⟩,⟨_,ys,yt,_⟩,⟨bs,_,_⟩,⟨st,si⟩,ti⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro rfl; exact bs (sc ..)
  · rintro rfl; exact ti rfl
  · rintro rfl; exact si (sc ..)
  · rintro rfl; exact et (sc ..)
  · rintro rfl; exact ys rfl
  · rintro rfl; exact yt rfl
  · rintro rfl; exact zy rfl
  · rintro rfl; exact st rfl
  · rintro rfl; exact zs rfl
  · rintro rfl; exact zt rfl

variable {o : C}

private def State (c : V → V → C) (o : C) (d : ℕ) (a : W)
    (R X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E ∧
    (∀ u ∈ E, tint c f u ≠ o) ∧ Hub c d (f a) ∧ ∀ b ∈ R, Rich c d (f a) (f b)

private lemma start (sc : ∀ x y, c x y = c y x) (p : Guard c o d)
    (dist : [a,b,i,j,e].Nodup) :
    State c o d a {b,e} {a,b,i,j,e} {(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)} := by
  obtain ⟨x,y,s,t,z,hub,r,r',n⟩ := p
  have h := (List.nodup_append.mp (show ([c x z,c t z,c x y,c s y,c x s,c x t,c s t] ++ [o]).Nodup from n)).1
  let f (u : W) := if u = a then x else if u = b then y else if u = i then s else if u = j then t else z
  simp at dist
  obtain ⟨⟨ab,ai,aj,ae⟩,⟨bi,bj,be⟩,⟨ij,ie⟩,je⟩ := dist
  have fa : f a = x := by simp [f]
  have fb : f b = y := by simp [f,Ne.symm ab]
  have fi : f i = s := by simp [f,Ne.symm ai,Ne.symm bi]
  have fj : f j = t := by simp [f,Ne.symm aj,Ne.symm bj,Ne.symm ij]
  have fe : f e = z := by simp [f,Ne.symm ae,Ne.symm be,Ne.symm ie,Ne.symm je]
  have vh := vertices sc h
  refine ⟨f,?_,?_,?_,by rwa [fa],?_⟩
  · have ok := distinct_image [a,b,i,j,e] f (by simpa only
        [List.map_cons,List.map_nil,fa,fb,fi,fj,fe] using vh)
    simpa using ok
  · have ok := distinct_image [(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)] (tint c f)
      (by simpa only [List.map_cons,List.map_nil,tint,fa,fb,fi,fj,fe] using h)
    simpa using ok
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    simp at n
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [tint,fa,fb,fi,fj,fe] <;> first | exact n.2.2.2.2.2.2 | exact n.2.2.2.2.2.1.2 | exact n.2.2.2.2.1.2.2 | exact n.2.2.2.1.2.2.2 | exact n.2.2.1.2.2.2.2 | exact n.2.1.2.2.2.2.2 | exact n.1.2.2.2.2.2.2
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · rwa [fa,fb]
  rwa [fa,fe]

private lemma turn (sc : ∀ x y, c x y = c y x) (p : Guard c o d)
    (dist : [a,b,i,j].Nodup) :
    State c o d a {b} {a,b,i,j} {(a,b),(i,b),(a,i),(a,j),(i,j)} := by
  obtain ⟨x,y,s,t,z,hub,r,_,n⟩ := p
  have h := (List.nodup_append.mp (show ([c x z,c t z,c x y,c s y,c x s,c x t,c s t] ++ [o]).Nodup from n)).1
  let f (u : W) := if u = a then x else if u = b then y else if u = i then s else t
  simp at dist
  obtain ⟨⟨ab,ai,aj⟩,⟨bi,bj⟩,ij⟩ := dist
  have fa : f a = x := by simp [f]
  have fb : f b = y := by simp [f,Ne.symm ab]
  have fi : f i = s := by simp [f,Ne.symm ai,Ne.symm bi]
  have fj : f j = t := by simp [f,Ne.symm aj,Ne.symm bj,Ne.symm ij]
  have vh := (List.nodup_append.mp (show ([x,y,s,t] ++ [z]).Nodup from vertices sc h)).1
  refine ⟨f,?_,?_,?_,by rwa [fa],by simpa [fa,fb] using r⟩
  · have ok := distinct_image [a,b,i,j] f (by simpa only
        [List.map_cons,List.map_nil,fa,fb,fi,fj] using vh)
    simpa using ok
  · have ok := distinct_image [(a,b),(i,b),(a,i),(a,j),(i,j)] (tint c f)
      (by simpa only [List.map_cons,List.map_nil,tint,fa,fb,fi,fj] using h.tail.tail)
    simpa using ok
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  simp at n
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> simp only [tint,fa,fb,fi,fj] <;> first | exact n.2.2.2.2.2.2 | exact n.2.2.2.2.2.1.2 | exact n.2.2.2.2.1.2.2 | exact n.2.2.2.1.2.2.2 | exact n.2.2.1.2.2.2.2

private lemma extend {A B : Type*} [DecidableEq A] [DecidableEq B] {s : Finset A}
    {f g : A → B} {u : A} (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x)
    (fresh : g u ∉ s.image f) : Set.InjOn g ↑(insert u s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl|ox <;> rcases mem_insert.mp hy with rfl|oy
  · rfl
  · exact (fresh (mem_image.mpr ⟨y,oy,(agree y oy).symm.trans eq.symm⟩)).elim
  · exact (fresh (mem_image.mpr ⟨x,ox,(agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox,agree y oy] at eq
    exact old ox oy eq

variable [DecidableEq V] [DecidableEq C]


private lemma locate (sc : ∀ x y, c x y = c y x) (p : Guard c o d)
    (plan : Recipe a R X E) (size : X.card + E.card + 1 ≤ d) : State c o d a R X E := by
  induction plan with
  | start =>
    obtain ⟨x,_,_,_,_,hub,_⟩ := p
    exact ⟨fun _ => x,by simp,by simp,by simp,hub,by simp⟩
  | turn b i j dist => exact turn sc p dist
  | seed b i j e dist => exact start sc p dist
  | @spine R X E old u fresh ih =>
    have sd := card_le_card (subset_insert (a,u) E)
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,vf,ef,clear,hub,rich⟩ := ih (by omega)
    obtain ⟨ha,hr,he⟩ := info old
    let F := (X.image f).image (c (f a)) ∪ E.image (tint c f)
    have lim : F.card + 1 ≤ d := by
      have a : F.card ≤ X.card + E.card := (card_union_le ..).trans
        (Nat.add_le_add (card_image_le.trans card_image_le) card_image_le)
      omega
    obtain ⟨y,safe,r⟩ := hub (insert o F) ((card_insert_le ..).trans lim)
    rw [mem_insert,not_or] at safe
    obtain ⟨so,safe⟩ := safe
    have free : y ∉ X.image f := fun hy => safe (mem_union_left _ (mem_image_of_mem _ hy))
    let g := Function.update f u y
    have same (s) (hs : s ∈ X) : g s = f s :=
      Function.update_of_ne (show s ≠ u from fun eq => fresh (eq ▸ hs)) _ _
    have read : g u = y := Function.update_self ..
    refine ⟨g,extend vf same (read.symm ▸ free),extend ef (tint_eq he same) ?_,?_,?_,?_⟩
    · change c (g a) (g u) ∉ _
      rw [same a ha,read]
      exact fun h => safe (mem_union_right _ h)
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · simpa only [tint,same a ha,read] using so
      rw [tint_eq he same z hz]
      exact clear _ hz
    · rwa [same a ha]
    · intro b' hb
      rw [same a ha]
      rcases mem_insert.mp hb with rfl|hb
      · rwa [read]
      rw [same _ (hr hb)]
      exact rich _ hb
  | @page R X E old b u marked fresh ih =>
    have sd := card_le_card ((subset_insert (b,u) E).trans (subset_insert (a,u) _))
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,vf,ef,clear,hub,rich⟩ := ih (by omega)
    obtain ⟨ha,hr,he⟩ := info old
    let F := (X.image f).image (c (f a)) ∪ E.image (tint c f)
    have lim : F.card + 1 ≤ d := by
      have a : F.card ≤ X.card + E.card := (card_union_le ..).trans
        (Nat.add_le_add (card_image_le.trans card_image_le) card_image_le)
      omega
    obtain ⟨y,h,safe,t⟩ := rich b marked (insert o F) ((card_insert_le ..).trans lim)
    rw [mem_insert,not_or] at safe t
    obtain ⟨so,safe⟩ := safe
    obtain ⟨toff,t⟩ := t
    have free : y ∉ X.image f := fun hy => safe (mem_union_left _ (mem_image_of_mem _ hy))
    let g := Function.update f u y
    have same (s) (hs : s ∈ X) : g s = f s :=
      Function.update_of_ne (show s ≠ u from fun eq => fresh (eq ▸ hs)) _ _
    have read : g u = y := Function.update_self ..
    have step : Set.InjOn (tint c g) ↑(insert (b,u) E) := by
      refine extend ef (tint_eq he same) ?_
      change c (g b) (g u) ∉ _
      rw [same _ (hr marked),read]
      exact fun ht => t (mem_union_right _ ht)
    refine ⟨g,extend vf same (read.symm ▸ free),extend step (fun _ _ => rfl) ?_,?_,?_,?_⟩
    · rw [image_insert]
      intro m
      rcases mem_insert.mp m with eq|m
      · simp only [tint,same a ha,same b (hr marked),read] at eq
        exact h.diff eq
      obtain ⟨e,em,eq⟩ := mem_image.mp m
      rw [tint_eq he same e em] at eq
      change tint c f e = c (g a) (g u) at eq
      rw [same a ha,read] at eq
      exact safe (mem_union_right _ (mem_image.mpr ⟨e,em,eq⟩))
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · simpa only [tint,same a ha,read] using so
      rcases mem_insert.mp hz with rfl|hz
      · simpa only [tint,same b (hr marked),read] using toff
      rw [tint_eq he same z hz]
      exact clear _ hz
    · rwa [same a ha]
    · intro b' hb
      rw [same a ha,same _ (hr hb)]
      exact rich _ hb



theorem ofPattern (p : Hinge.Pattern a R X E) : Recipe a R X E := by
  induction p with
  | seed b i j e h => exact .seed b i j e h
  | spine _ h ih => exact .spine ih h
  | page _ m h ih => exact .page ih m h

open Canopy SmallTrees
variable {S : Finset W} {G : W → W → Prop}
private lemma fill (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Recipe a {b} X E)
    (sub : X ⊆ S) (old : ∀ x ∈ X, ∀ y ∈ X, G x y → draw E x y)
    (rest : ∀ x ∈ S, x ∉ X → ∀ y ∈ S, G x y → y=a ∨ y=b) :
    ∃ D, Recipe a {b} S D ∧ Fits S G S D := by
  have step (T : Finset W) (st : T ⊆ S) (dis : Disjoint T X) :
      ∃ D, Recipe a {b} (T ∪ X) D ∧ ∀ x ∈ T ∪ X, ∀ y ∈ T ∪ X, G x y → draw D x y := by
    induction T using Finset.induction_on with
    | empty => rw [empty_union];exact ⟨E,p,old⟩
    | @insert u T fresh ih =>
      have su : T ⊆ S := (subset_insert ..).trans st
      have no : u ∉ X := disjoint_left.mp dis (mem_insert_self ..)
      obtain ⟨D,prev,cover⟩ := ih su (Disjoint.mono_left (subset_insert ..) dis)
      rw [insert_union]
      have new (x) (hx : x ∈ T ∪ X) (ux : G u x) :
          (x,u) ∈ insert (a,u) (insert (b,u) D) := by
        rcases rest _ (st (mem_insert_self ..)) no x (union_subset su sub hx) ux with rfl|rfl <;> simp
      refine ⟨_,.page prev (mem_singleton_self _) (by simp [fresh,no]),?_⟩
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl|x' <;> rcases mem_insert.mp hy with rfl|y'
      · exact (loop _ e).elim
      · exact .inr (new _ y' e)
      · exact .inl (new _ x' (sym _ _ e))
      exact (cover x x' y y' e).imp (fun h => mem_insert_of_mem (mem_insert_of_mem h))
        (fun h => mem_insert_of_mem (mem_insert_of_mem h))
  obtain ⟨D,plan,h⟩ := step (S \ X) sdiff_subset sdiff_disjoint
  rw [sdiff_union_of_subset sub] at plan h
  exact ⟨D,plan,id,fun _ _ _ _ e => e,fun _ h => h,h⟩

private lemma short_plan (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ap : Apex G S a) (h : StarBase G S a ∨ TurnBase G S a) :
    ∃ b D, Recipe a {b} S D ∧ Fits S G S D := by
  rcases h with ⟨b,hb,all⟩|⟨b,i,j,hb,hi,hj,distinct,_,_,bj,all⟩
  · have p : Recipe a {b} {b,a} {(a,b)} :=
      .spine .start (by simp [Ne.symm hb.2])
    refine ⟨b,fill sym loop p (insert_subset hb.1 (singleton_subset_iff.mpr ap.1)) ?_ ?_⟩
    · intro x hx y hy e
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first
        | exact (loop _ e).elim
        | simp [draw]
    intro x hx no y hy e
    by_cases ay : a = y
    · exact .inl ay.symm
    simp at no
    exact .inr ((all _ _ ⟨hx,Ne.symm no.2⟩ ⟨hy,ay⟩ e).resolve_left no.1)
  refine ⟨b,fill sym loop (.turn b i j distinct)
    (insert_subset ap.1 (insert_subset hb.1 (insert_subset hi.1 (singleton_subset_iff.mpr hj.1)))) ?_ ?_⟩
  · intro x hx y hy e
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> first
      | exact (loop _ e).elim
      | exact (bj e).elim
      | exact (bj (sym _ _ e)).elim
      | simp [draw]
  intro x hx no y hy e
  by_cases ay : a = y
  · exact .inl ay.symm
  simp at no
  right
  rcases all _ _ ⟨hx,Ne.symm no.1⟩ ⟨hy,ay⟩ e with t|t|t|t
  · exact (no.2.1 t).elim
  · exact t
  · exact (no.2.2.1 t.1).elim
  exact (no.2.2.2 t.1).elim


theorem recipe (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (h : Bottleneck G S a) : ∃ R E, Recipe a R S E ∧ Fits S G S E := by
  rcases reduce_shape sym loop p h with j|j|j
  · obtain ⟨b,e,t,u⟩ := short_plan sym loop p.apex (.inl j)
    exact ⟨_,e,t,u⟩
  · obtain ⟨b,e,t,u⟩ := short_plan sym loop p.apex (.inr j)
    exact ⟨_,e,t,u⟩
  obtain ⟨_,_,x,y⟩ := Hinge.recognize sym loop p.apex j
  exact ⟨_,_,ofPattern x,y⟩

def Clean (c : V → V → C) (o : C) (G : W → W → Prop) :=
  ∃ f : W → V, Function.Injective f ∧ Link.Unique c G f ∧ ∀ x y, G x y → c (f x) (f y) ≠ o

theorem realize [Fintype W] (sc : ∀ x y, c x y = c y x) (p : Guard c o d)
    (plan : Recipe a R univ E) (fit : Fits univ G univ E)
    (size : Fintype.card W + E.card + 1 ≤ d) : Clean c o G := by
  obtain ⟨f,vf,ef,safe,_⟩ := locate sc p plan (by simpa)
  obtain ⟨g,vg,mem,rel⟩ := fit
  have u (x : W) := mem_univ x
  refine ⟨f ∘ g,fun x y h => vg (u x) (u y) (vf (u _) (u _) h),?_,?_⟩
  · intro x y xy i j ij eq
    change c (f (g x)) (f (g y)) = c (f (g i)) (f (g j)) at eq
    rcases rel x (u _) y (u _) xy with l|l <;> rcases rel i (u _) j (u _) ij with r|r
    · obtain ⟨h,t⟩ := Prod.mk.inj (ef l r eq)
      exact .inl ⟨vg (u _) (u _) h,vg (u _) (u _) t⟩
    · obtain ⟨h,t⟩ := Prod.mk.inj (ef l r (eq.trans (sc _ _)))
      exact .inr ⟨vg (u _) (u _) h,vg (u _) (u _) t⟩
    · obtain ⟨h,t⟩ := Prod.mk.inj (ef l r ((sc _ _).trans eq))
      exact .inr ⟨vg (u _) (u _) t,vg (u _) (u _) h⟩
    obtain ⟨h,t⟩ := Prod.mk.inj (ef l r ((sc _ _).trans (eq.trans (sc _ _))))
    exact .inl ⟨vg (u _) (u _) t,vg (u _) (u _) h⟩
  intro x y xy
  rcases rel x (u _) y (u _) xy with h|h
  · exact safe _ h
  rw [sc]
  exact safe _ h

end Rainbow.Scar
