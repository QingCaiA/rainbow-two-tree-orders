import Rainbow.ScaleLoss
import Rainbow.Repeat
import Rainbow.Mixed

/-! Uniform quotas at the four-thirds scale, including an adaptive local test. -/
noncomputable section
namespace Rainbow.Damage
open Finset Filter Routes Link
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {L p q k n : ℕ}

/-- The graph, the division constant and the number of colours determine the order.
The distribution and the distinguished small palette precede all other choices. -/
def Strong (G : W → W → Prop) (L : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ (w : Fin k → ℕ) (B : Finset (Fin k)), (∑ i, w i) = n.choose 2 ∧
      (∀ i, w i ≤ n^2/k+1) ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (U : Finset (Fin n)) (F : Finset (Fin k)) (Z : Fin n → Fin n → Prop),
        U.card^3 ≤ k^2 → (∀ x y, Z x y ↔ Z y x) →
        (L * chargeRows c (univ \ U) B (spoil c F Z) ≤ 2*k^2 ∨
         (F.card^3 ≤ k ∧ (L * load (univ \ U) Z ≤ k^2 ∨
            ∀ x ∈ univ \ U, (degreeLoss (univ \ U) Z x)^3 ≤ k^2))) →
        hit c (univ \ U) F Z G

theorem Strong.stock (h : Strong G L) : Stock G L := by
  unfold Stock
  filter_upwards [h] with k ok
  obtain ⟨w,B,ws,_,ex,win⟩ := ok
  refine ⟨w,ws,ex,?_⟩
  intro c hc U F hu hf
  obtain ⟨f,i,a,t,d,_⟩ := win c hc U F (fun _ _ => False) hu (fun _ _ => Iff.rfl)
    (.inr ⟨hf,.inl (by simp [load,volume,Book.count,Book.sel])⟩)
  exact ⟨f,i,a,t,d⟩

private lemma normalize {R b u z : ℕ} (pos : 0 < R) (rel : k ≤ 8*R*b)
    (small : (16*R)^2*u ≤ k^2) (damage : (16*R)^2*z ≤ 2*k^2) :
    4*u ≤ b^2 ∧ 2*z ≤ b^2 := by
  have pos' : 0 < (8*R)^2 := by positivity
  have e := Nat.pow_le_pow_left rel 2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos'
    linarith only [e,small]
  apply Nat.le_of_mul_le_mul_left _ pos'
  linarith only [e,damage]

/-- Throughout the permitted interval, the budgets depend on the actual n. -/
def Window (G : W → W → Prop) (L k n : ℕ) : Prop :=
  ∃ (w : Fin k → ℕ) (B : Finset (Fin k)), (∑ i, w i) = n.choose 2 ∧
    (∀ i, w i ≤ n^2/k+1) ∧ (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
    ∀ (U : Finset (Fin n)) (F : Finset (Fin k)) (Z : Fin n → Fin n → Prop),
      L*(U.card*n) ≤ k^2 → (∀ x y, Z x y ↔ Z y x) →
      L*chargeRows c (univ \ U) B (spoil c F Z) ≤ 2*k^2 → hit c (univ \ U) F Z G

set_option maxHeartbeats 800000 in
theorem interval (rule : FromGrid G p q) :
    ∃ L : ℕ, 4 ≤ L ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k ≤ n →
      n^3*L^3 ≤ k^4 → Window G L k n := by
  let R := factor q + 3
  let L := (16*R)^2
  let z := price q p p
  have rp : 0 < R := by unfold R; omega
  have wide : 4 ≤ L := by unfold L; nlinarith
  refine ⟨L,wide,?_⟩
  filter_upwards [eventually_ge_atTop (4*R),
    eventually_ge_atTop ((4*p+z+z^3)*(4*R))] with k ok more
  intro n nk top
  have hk : 1 ≤ k := by omega
  have plan := range_budget (4*p+z+z^3) R k n rp ok more nk top
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,large,rel,eq,many⟩ := plan
  subst A
  refine ⟨w,B,ws,wa,any_budget hk _ ws,?_⟩
  intro c hc U F Z hu sym budget
  let S := univ \ U
  obtain ⟨vertices,paid⟩ := normalize rp rel hu budget
  have H : Caps c univ B b (n^2/k+1) :=
    ⟨hc.1,bp,ba,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have total : mass c univ B = 2*∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  have drop := remove_loss H _ Subset.rfl U ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero,card_univ,Fintype.card_fin] at drop
  have sub : S ⊆ univ := sdiff_subset
  have sz : S.card ≤ n := by simpa only [card_univ,Fintype.card_fin] using card_le_card sub
  have small : z^3 ≤ b^2 := (show z^3 ≤ b by omega).trans (Nat.le_self_pow (by decide) _)
  apply local_transfer rule (H.sub sub Subset.rfl) (sz.trans cap)
    ((Nat.mul_le_mul_left _ sz).trans size) ((Nat.pow_le_pow_left sz _).trans room)
    (by omega) (by change z ≤ b; omega)
    ((Nat.mul_le_mul_left _ sz).trans (cube_fit small room)) sym paid
  unfold R at many
  change mass c univ B ≤ mass c S B + 2*U.card*n at drop
  linarith only [many,total,drop,vertices,paid,Nat.zero_le (factor q*b^2)]

theorem promote_grid (rule : FromGrid G p q) : ∃ L : ℕ, 0 < L ∧ Strong G L := by
  obtain ⟨L,wide,win⟩ := interval rule
  refine ⟨L,by omega,?_⟩
  unfold Strong
  filter_upwards [win,eventually_ge_atTop 1,
    eventually_ge_atTop ((2*L)^3)] with k plan hk big
  obtain ⟨nk,top⟩ := cube_floor k L (by omega) big
  obtain ⟨w,B,ws,wa,ex,good⟩ := plan _ nk top
  refine ⟨w,B,ws,wa,ex,?_⟩
  intro c hc U F Z hu sym test
  apply good c hc U F Z (small_product top hu) sym
  rcases test with t | ⟨hf,he⟩
  · exact t
  exact bounded_cost hk wide top (by omega) wa hc _ B F Z hf he

variable {A D E A' D' E' : Type*}
  [Fintype A] [Fintype D] [Fintype E] [Fintype A'] [Fintype D'] [Fintype E']

theorem robust_join (l : E → A) (r : E → D) (a : A)
    (l' : E' → A') (r' : E' → D') (a' : A') (m : ℕ) :
    ∃ L : ℕ, 0 < L ∧ Strong (Splice l r a l' r' a' m) L := by
  obtain ⟨_,_,rule⟩ := spliced_grid l r a l' r' a' m
  exact promote_grid rule

noncomputable abbrev family (t m : ℕ) :=
  Join (Bip t) (anchor t) (Bip 2) (anchor 2) m

theorem growing_family (t m : ℕ) (ht : 4 ≤ t) :
    ∃ L : ℕ, 0 < L ∧ Strong (family t m) L ∧
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r*(t+m+7)^2)^3 ≤ k →
      ∃ N : ℕ, IsLeast {n | Graph.Universal univ (many (family t m) r) k n} N ∧
        cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨L,pos,pass⟩ := robust_join (pole t) (pole t) () (pole 2) (pole 2) () m
  have s : Strong (family t m) L := pass
  have up : Middle (family t m) := (example_family t m ht).2.2.1
  refine ⟨L,pos,s,?_⟩
  filter_upwards [many_order pos s.stock up] with k ok
  intro r hr bound
  apply ok r hr
  have size : Fintype.card (Node ((Unit ⊕ Unit) ⊕ Fin t) ((Unit ⊕ Unit) ⊕ Fin 2) m) + 1 =
      t+m+7 := by simp [Node]; omega
  rwa [size]

end Rainbow.Damage
