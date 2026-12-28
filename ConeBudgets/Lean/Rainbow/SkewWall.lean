import Rainbow.Paths
import Rainbow.SkewTile
import Rainbow.BookB2

namespace Rainbow.Skew
open Canopy Link Damage
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {W C V : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W}
  {a u v w t : W} {c : W → W → C}

private lemma spoke (R : RainbowOn c G S) (p : Apex G S a)
    (hu : BaseVertex S a u) (hv : BaseVertex S a v) (e : G u v) :
    c u v ≠ c a u ∧ c u v ≠ c a v := by
  have h := R u hu.1 v hv.1 e a p.1
  exact ⟨fun r => (h _ hu.1 (p.2 _ hu.1 hu.2) r).elim (fun g => hu.2 g.1.symm)
    (fun g => hv.2 g.2.symm),fun r => (h _ hv.1 (p.2 _ hv.1 hv.2) r).elim
    (fun g => hu.2 g.1.symm) (fun g => hv.2 g.2.symm)⟩

private lemma unique (R : RainbowOn c G S) (p : Apex G S a)
    (hu : BaseVertex S a u) (hv : BaseVertex S a v) (e : c a u = c a v) : u = v :=
  of_not_not fun ne => fork R p.1 hu.1 hv.1 (p.2 _ hu.1 hu.2) (p.2 _ hv.1 hv.2) ne e

private lemma earlier (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (sc : ∀ x y, c x y = c y x)
    (test : ∃ i j p q, Four G S a i j p q) (live : ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ t, c x y ≠ l.mark t) {r : ℕ} (less : r < l.level a)
    (all : ∀ z, BaseVertex S a z → l.level z = r) : False := by
  have used (x) (hx : BaseVertex S a x) : c a x = l.primary x :=
    (sc _ _).trans (l.outer _ hx.1 _ p.1 ((all _ hx).trans_lt less))
  have edge (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (e : G x y)
      (ny : ¬ l.right y) : l.right x ∧ c x y = l.ink x := by
    have sh := l.inner _ hy.1 _ hx.1 ((all _ hy).trans (all _ hx).symm)
    have diff := spoke R p hy hx (sym _ _ e)
    rw [used _ hy,used _ hx] at diff
    by_cases rx : l.right x
    · exact ⟨rx,(sc x y).trans ((sh.2.1 ny rx).resolve_left diff.1)⟩
    exact ((sh.2.2 ny rx).elim diff.1 diff.2).elim
  have single (x y z) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (hz : BaseVertex S a z)
      (xy : G x y) (xz : G x z) (ny : ¬ l.right y) (nz : ¬ l.right z) : y = z :=
    of_not_not fun ne => fork R hx.1 hy.1 hz.1 xy xz ne
      ((edge _ _ hx hy xy ny).2.trans (edge _ _ hx hz xz nz).2.symm)
  have cover : ∀ u v w t, Four G S a u v w t →
      (l.right u ∧ l.right v) ∨ (l.right v ∧ l.right w) ∨ (l.right w ∧ l.right t) := by
    intro u v w t b
    have d := b.distinct
    simp at d
    by_contra! bad
    have nv : ¬ l.right v := by
      intro rv
      exact d.1.2.1 (single v u w b.second b.first b.third (sym _ _ b.e) b.f
        (fun ru => bad.1 ru rv) (bad.2.1 rv))
    have rw' := (edge w v b.third b.second (sym _ _ b.f) nv).1
    exact d.2.1.2 (single w v t b.third b.second b.last (sym _ _ b.f) b.g nv (bad.2.2 rw'))
  have dead (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (e : G x y) (d : l.right x ∧ l.right y) : False :=
    live x hx.1 y hy.1 e _ ((l.inner _ hx.1 _ hy.1 ((all _ hx).trans (all _ hy).symm)).1 d.1 d.2)
  obtain ⟨u,v,w,t,h⟩ := test
  exact (cover _ _ _ _ h).elim (dead _ _ h.first h.second h.e)
    (fun hh => Or.elim hh (dead _ _ h.second h.third h.f) (dead _ _ h.third h.last h.g))

private lemma left_apex (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (_sc : ∀ x y, c x y = c y x)
    (test : ∃ i j p q, Four G S a i j p q) (live : ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ t, c x y ≠ l.mark t) (late : ∀ z, BaseVertex S a z → l.level a ≤ l.level z)
    (left : ¬ l.right a) : False := by
  let D (x) := l.level x = l.level a ∧ l.right x
  let special (x) := c a x = l.primary a
  have one (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (sx : special x) (sy : special y) := unique R p hx hy (sx.trans sy.symm)
  have loc (x) (hx : BaseVertex S a x) (nx : ¬ special x) :
      l.level x = l.level a ∧ (D x → c a x = l.ink x) ∧ (¬ D x → c a x = l.primary x) := by
    have eq := ((late _ hx).eq_or_lt.resolve_right
      (fun h => nx (l.outer _ p.1 _ hx.1 h))).symm
    have sh := l.inner _ p.1 _ hx.1 eq.symm
    exact ⟨eq,fun dx => (sh.2.1 left dx.2).resolve_left nx,
      fun nd => (sh.2.2 left (fun r => nd ⟨eq,r⟩)).resolve_left nx⟩
  have force (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (xy : G x y) (nx : ¬ special x) (ny : ¬ special y) : D x ∧ D y := by
    have fix (u v) (hu : BaseVertex S a u) (hv : BaseVertex S a v) (uv : G u v)
        (nu : ¬ special u) (nv : ¬ special v) : D u := by
      obtain ⟨eu,_,pu⟩ := loc _ hu nu
      obtain ⟨ev,iv,pv⟩ := loc _ hv nv
      have sh := l.inner _ hu.1 _ hv.1 (eu.trans ev.symm)
      have h := spoke R p hu hv uv
      by_contra ndu
      have lu : ¬ l.right u := fun r => ndu ⟨eu,r⟩
      rw [pu ndu] at h
      by_cases rv : l.right v
      · rw [iv ⟨ev,rv⟩] at h
        exact (sh.2.1 lu rv).elim h.1 h.2
      rw [pv (fun d => rv d.2)] at h
      exact (sh.2.2 lu rv).elim h.1 h.2
    exact ⟨fix _ _ hx hy xy nx ny,fix _ _ hy hx (sym _ _ xy) ny nx⟩
  have cover : ∀ u v w t, Four G S a u v w t → (D u ∧ D v) ∨ (D v ∧ D w) ∨ (D w ∧ D t) := by
    intro u v w t b
    have d := b.distinct
    simp at d
    by_cases su : special u
    · exact .inr (.inr (force _ _ b.third b.last b.g
        (fun e => d.1.2.1 (one _ _ b.first b.third su e))
        (fun e => d.1.2.2 (one _ _ b.first b.last su e))))
    by_cases sv : special v
    · exact .inr (.inr (force _ _ b.third b.last b.g
        (fun e => d.2.1.1 (one _ _ b.second b.third sv e))
        (fun e => d.2.1.2 (one _ _ b.second b.last sv e))))
    exact .inl (force _ _ b.first b.second b.e su sv)

  have dead (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (e : G x y) (d : D x ∧ D y) : False :=
    live x hx.1 y hy.1 e _ ((l.inner _ hx.1 _ hy.1 (d.1.1.trans d.2.1.symm)).1 d.1.2 d.2.2)
  obtain ⟨u,v,w,t,h⟩ := test
  exact (cover _ _ _ _ h).elim (dead _ _ h.first h.second h.e)
    (fun hh => Or.elim hh (dead _ _ h.second h.third h.f) (dead _ _ h.third h.last h.g))

private lemma right_apex (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (sc : ∀ x y, c x y = c y x)
    (test : ∃ i j p q, Four G S a i j p q) (live : ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ t, c x y ≠ l.mark t)
    (late : ∀ z, BaseVertex S a z → l.level a ≤ l.level z)
    (right : l.right a) : False := by
  have paid (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (e : G x y) (ex : l.level x = l.level a) (ne : c a x ≠ l.ink a) :
      ¬l.right x ∧ c x y ≠ l.primary x := by
    have left : ¬l.right x := fun rx => live a p.1 x hx.1 (p.2 _ hx.1 hx.2) _
      ((l.inner _ p.1 _ hx.1 ex.symm).1 right rx)
    have j := (l.inner _ hx.1 _ p.1 ex).2.1 left right
    rw [sc] at j
    exact ⟨left,fun h => (spoke R p hx hy e).1 (h.trans (j.resolve_right ne).symm)⟩
  have meet (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (e : G x y)
      (n : x ≠ y) : c a x = l.ink a ∨ c a y = l.ink a := by
    by_contra! no
    rcases (late _ hx).eq_or_lt with ex|ex <;> rcases (late _ hy).eq_or_lt with ey|ey
    · have i := paid _ _ hx hy e ex.symm no.1
      have j := paid _ _ hy hx (sym _ _ e) ey.symm no.2
      have k := (l.inner _ hx.1 _ hy.1 (ex.symm.trans ey)).2.2 i.1 j.1
      exact k.elim i.2 (fun h => j.2 ((sc _ _).trans h))
    · exact (paid _ _ hx hy e ex.symm no.1).2 (l.outer _ hx.1 _ hy.1 (ex.symm.trans_lt ey))
    · exact (paid _ _ hy hx (sym _ _ e) ey.symm no.2).2 (l.outer _ hy.1 _ hx.1 (ey.symm.trans_lt ex))
    exact n (unique R p hx hy ((l.outer _ p.1 _ hx.1 ex).trans (l.outer _ p.1 _ hy.1 ey).symm))
  obtain ⟨u,v,w,t,h⟩ := test
  have dist := h.distinct
  simp at dist
  have one {x y} (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (i : c a x = l.ink a) (j : c a y = l.ink a) := unique R p hx hy (i.trans j.symm)
  rcases meet _ _ h.first h.second h.e dist.1.1 with j|j <;>
    rcases meet _ _ h.third h.last h.g dist.2.2 with k|k
  · exact dist.1.2.1 (one h.first h.third j k)
  · exact dist.1.2.2 (one h.first h.last j k)
  · exact dist.2.1.1 (one h.second h.third j k)
  exact dist.2.1.2 (one h.second h.last j k)

private lemma impossible (l : Layers c S) (R : RainbowOn c G S) (p : Grown G a S)
    (sym : ∀ x y, G x y → G y x) (_loop : ∀ x, ¬ G x x)
    (sc : ∀ x y, c x y = c y x) (test : ∃ i j p q, Four G S a i j p q) (live : ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ t, c x y ≠ l.mark t) : False := by
  let tag (x) := min (l.level x) (l.level a)
  have ap := p.apex
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ S) (nx : a ≠ x) (ny : a ≠ y)
      (xy : G x y) : tag x = tag y := by
    have e : c a x ≠ c x y := by
      intro h
      rcases R a ap.1 x hx (ap.2 _ hx nx) x hx y hy xy h with t'|t'
      · exact nx t'.1
      exact ny t'.1
    have g : c a y ≠ c x y := by
      intro h
      rcases R a ap.1 y hy (ap.2 _ hy ny) x hx y hy xy h with t'|t'
      · exact nx t'.1
      exact ny t'.1
    unfold tag
    by_contra n
    rcases lt_or_gt_of_ne n with lt|lt
    · exact e (by rw [sc a x,l.outer _ hx _ ap.1 (by omega),l.outer _ hx _ hy (by omega)])
    exact g (by rw [sc a y,sc x y,l.outer _ hy _ ap.1 (by omega),l.outer _ hy _ hx (by omega)])
  obtain ⟨b,_,_,h⟩ := p.constant tag eq

  by_cases early : tag b < l.level a
  · apply earlier l R ap sym sc test live early
    intro z hz
    have j := h z hz.1 hz.2
    unfold tag at *
    omega
  have late (z) (hz : BaseVertex S a z) : l.level a ≤ l.level z := by
    have j := h z hz.1 hz.2
    unfold tag at *
    omega
  by_cases right : l.right a
  · exact right_apex l R ap sym sc test live late right
  exact left_apex l R ap sym sc test live late right


theorem noMarked [Fintype W] [Fintype V] {col : V → V → C} {col' : V → V → C} {F : Finset C}
    {j : C} (l : Layers col univ) (mark : ∀ z, l.mark z = j)
    (sc : ∀ x y, col x y = col y x)
    (agree : ∀ x y, x ≠ y → col' x y ∉ F → col' x y = col x y)
    (mem : j ∈ F) (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (test : ∃ i j p q, Four G univ a i j p q) :
    ¬Protected col' univ F G := by
  rintro ⟨f,inj,_,unique',safe⟩
  let L : Layers (fun x y => col (f x) (f y)) univ :=
    ⟨l.level ∘ f,l.primary ∘ f,l.mark,l.right ∘ f,l.ink ∘ f,
     fun _ _ _ _ => l.outer _ (mem_univ _) _ (mem_univ _),
     fun _ _ _ _ => l.inner _ (mem_univ _) _ (mem_univ _)⟩
  have eq (x y) (e : G x y) := agree _ _ (inj.ne (show x ≠ y from fun t => loop y (t ▸ e))) (safe x y e)
  apply impossible L _ p sym loop (fun _ _ => sc _ _) test
  · intro x _ y _ xy z h
    exact safe _ _ xy (by rw [eq x y xy,h]; change l.mark z ∈ F; rwa [mark])
  intro x _ y _ xy i _ u _ iu h
  exact unique' _ _ xy _ _ iu ((eq x y xy).trans (h.trans (eq i u iu).symm))

end Rainbow.Skew
