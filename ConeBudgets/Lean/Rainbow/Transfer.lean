import Rainbow.Assembly
import Rainbow.Simultaneous
import Rainbow.FanBudget

/-! A finite transfer principle followed by one possible scaling.
Only the small mass outside each family of usable roots is tested. -/
noncomputable section
namespace Rainbow.Link
open Finset Filter
open scoped Classical

variable {A D V C : Type*} {m h : ℕ} {G : A → A → Prop} {J : D → D → Prop}
    {a : A} {d : D} {c : V → V → C} {S X : Finset V} {B F : Finset C}
    {b M : ℕ}

noncomputable def roots (c : V → V → C) (S : Finset V) (G : A → A → Prop) (a : A) (h : ℕ) :=
  Book.sel S (Supply c S G a h)

noncomputable def charge (h : ℕ) := 2*(space h*rate h + 1)

variable [DecidableEq V] [DecidableEq C]

/-- A gap in the mass after removing X suffices. One exceptional vertex costs n. -/
theorem ready_of_drop (H : Caps c S B b M) (sub : X ⊆ S)
    (gap : mass c (S \ X) B + 2*(space h*rate h*b^2 + S.card) < mass c S B) :
    Ready c S B X b h := by
  refine ⟨sub,?_⟩
  by_contra! bad
  let P (x : V) := rate h*b < (nbr c S B x).card
  have paid : (∑ x ∈ X, (nbr c S B x).card) ≤ space h*rate h*b^2 + S.card := by
    calc
      _ ≤ ∑ x ∈ X, (rate h*b + if P x then S.card else 0) := by
        apply sum_le_sum
        intro x _
        split
        · exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
        rename_i v
        exact (le_of_not_gt v).trans (Nat.le_add_right _ _)
      _ = X.card*(rate h*b) + (X.filter P).card*S.card := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      _ ≤ space h*b*(rate h*b) + 1*S.card :=
        Nat.add_le_add (Nat.mul_le_mul_right _ bad.1) (Nat.mul_le_mul_right _ bad.2)
      _ = _ := by ring
  have e : S \ (S \ X) = X := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun r => by by_contra n; exact r.2 ⟨r.1,n⟩, fun t => ⟨sub t,fun z => z.2 t⟩⟩
  have drop := mass_drop H.sym B (show S \ X ⊆ S from sdiff_subset)
  rw [e] at drop
  omega

lemma two (H : Caps c S B b M) (_hh : 3 ≤ h) (p : Ready c S B X b h) :
    1 < X.card := by
  rcases p.2 with big|high
  · have := Nat.le_mul_of_pos_right (space h) H.pos
    unfold space at *
    omega
  exact high.trans_le (card_filter_le _ _)

variable [Fintype A]

/-- At length one this version requires the forbidden palette to be empty. -/
theorem bridge (H : Caps c S B b M) (hh : 3 ≤ h) (le : m+1 ≤ h) (hf : F.card ≤ h)
    (len : 2 ≤ m ∨ (m = 0 ∧ F = ∅))
    (L : Ready c S B (roots c S G a (budget A m h)) b h)
    (R : Ready c S B (roots c S J d (budget A m h)) b h) :
    Protected c S F (Join G a J d m) := by
  have path : reach c S F (roots c S G a (budget A m h)) (roots c S J d (budget A m h)) (m+1) := by
    rcases len with long|⟨rfl,rfl⟩
    · exact connect H hh hf L R (by omega) le
    obtain ⟨x,hx,_⟩ := one_lt_card.mp (two H hh L)
    obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ _ ⊆ ({x} : Finset V) from
      fun u => not_le_of_gt (two H hh R) ((card_le_card u).trans (card_singleton _).le))
    have ne := mt mem_singleton.mpr out
    have p := (Trail.start c ∅ (L.1 hx)).step (R.1 hy) (by simp [verts,ne])
      (by simp) (by simp [links])
    exact ⟨_,p,by simpa,by simpa⟩
  obtain ⟨p,t,s,z⟩ := path
  exact assemble H.sym t hf (Book.mem_sel.mp s).2 (Book.mem_sel.mp z).2

/-- Finite two-input version. Neither mass test implies any condition on the other. -/
theorem transmit (H : Caps c S B b M) (hh : 3 ≤ h) (le : m+1 ≤ h) (hf : F.card ≤ h)
    (len : 2 ≤ m ∨ (m = 0 ∧ F = ∅))
    (L : mass c (S \ roots c S G a (budget A m h)) B +
      2*(space h*rate h*b^2 + S.card) < mass c S B)
    (R : mass c (S \ roots c S J d (budget A m h)) B +
      2*(space h*rate h*b^2 + S.card) < mass c S B) :
    Protected c S F (Join G a J d m) :=
  bridge H hh le hf len (ready_of_drop H (fun _ v => (Book.mem_sel.mp v).1) L)
    (ready_of_drop H (fun _ v => (Book.mem_sel.mp v).1) R)

/-- A certificate at the four-thirds scale. There is no reference to
connectors or to any second graph in this test. -/
noncomputable def Certified (G : A → A → Prop) (a : A) : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, ∀ {n k b M : ℕ} {c : Fin n → Fin n → Fin k}
    {S : Finset (Fin n)} {B : Finset (Fin k)}, Caps c S B b M →
    S.card ≤ M → M*S.card ≤ b^3 → S.card^3 ≤ b^4 → K ≤ b →
    mass c (S \ roots c S G a j) B ≤ K*b^2

/-- A single vector, even when vertices and colours are lost adaptively. -/
noncomputable def Budgeted {W : Type*} (K : W → W → Prop) (t : ℕ) :=
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / P⌋₊
    ∃ (b : ℕ) (w : Fin k → ℕ), t ≤ b ∧ k ≤ P*b ∧ t*n ≤ b^2 ∧
      (∑ i, w i) = n.choose 2 ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (U : Finset (Fin n)) (F : Finset (Fin k)), U.card*n ≤ b^2 → F.card ≤ t →
        Protected c (univ \ U) F K

set_option maxHeartbeats 850000 in
theorem promote {W : Type*} {K : W → W → Prop} {t : ℕ} (z : ℕ)
    (supply : ∀ {n k b M : ℕ} {c : Fin n → Fin n → Fin k}
      {S : Finset (Fin n)} {B F : Finset (Fin k)}, Caps c S B b M →
      S.card ≤ M → M*S.card ≤ b^3 → S.card^3 ≤ b^4 → z ≤ b →
      z*b^2 < mass c S B → F.card ≤ t → Protected c S F K) :
    Budgeted K t := by
  let K := z+2
  have kp : 1 ≤ K := by unfold K; omega
  have q : 8*K ≤ (16*K)^2 := by nlinarith
  refine ⟨(16*K)^2,by omega,?_⟩
  filter_upwards [scale_budget (z+t+t^3) K kp,eventually_ge_atTop 1] with k low hk
  let n := ⌊cubeScale k / (↑((16*K)^2 : ℕ) : ℝ)⌋₊
  obtain ⟨hn,b,M,w,B,ws,bp,ba,wa,wb,size,cap,room,big,rel,_,large⟩ := low
  have tn : t*n ≤ b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    have t3 := (show t^3 ≤ b by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    exact (Nat.mul_le_mul t3 room).trans (by ring_nf; exact le_rfl)
  refine ⟨b,w,by omega,rel.trans (Nat.mul_le_mul_right _ q),tn,ws,any_budget hk w ws,?_⟩
  intro c hc U F del few
  have H : Caps c univ B b M :=
    ⟨hc.1,bp,ba,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  let S := univ \ U
  have sub : S ⊆ univ := sdiff_subset
  have sz : S.card ≤ n := by simpa only [card_univ,Fintype.card_fin] using card_le_card sub
  have small := sz.trans cap
  have sc := (Nat.mul_le_mul_left M sz).trans size
  have rc := (Nat.pow_le_pow_left sz 3).trans room
  have hh := H.sub sub Subset.rfl
  have mass0 : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  have pay : mass c univ B ≤ mass c S B + 2*b^2 := by
    have e := remove_loss H _ Subset.rfl U ∅
    simp only [sdiff_empty,card_empty, Nat.mul_zero,Nat.zero_mul,add_zero,card_univ,
      Fintype.card_fin,mul_assoc] at e
    exact e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ del) _)
  apply supply hh small sc rc (by omega) _ few
  unfold K at large
  linarith only [large,mass0,pay,Nat.zero_le (∑ i ∈ B, w i)]

theorem quota (L : Certified G a) (R : Certified J d) (m t : ℕ)
    (len : m ≠ 1) (direct : m = 0 → t = 0) : Budgeted (Join G a J d m) t := by
  let h := m+t+3
  obtain ⟨r,X⟩ := L (budget A m h)
  obtain ⟨s,Y⟩ := R (budget A m h)
  apply promote (r+s+charge h)
  intro n k b M c S B F H small sc rc big large few
  have ok : 2 ≤ m ∨ (m = 0 ∧ F = ∅) := by
    by_cases z : m = 0
    · exact .inr ⟨z,card_eq_zero.mp (by have := direct z; omega)⟩
    omega
  apply transmit H (h := h) (by unfold h; omega) (by unfold h; omega) (by unfold h; omega) ok
  · have u := X H small sc rc (by omega)
    unfold charge at large
    linarith only [u,large,small,H.sq,Nat.zero_le (s*b^2)]
  have v := Y H small sc rc (by omega)
  unfold charge at large
  linarith only [v,large,small,H.sq,Nat.zero_le (r*b^2)]

end Rainbow.Link
