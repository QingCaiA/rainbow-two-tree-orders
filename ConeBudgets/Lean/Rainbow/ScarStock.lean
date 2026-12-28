import Rainbow.ScarPlace
import Rainbow.LawB2

noncomputable section
namespace Rainbow.Scar
open Finset Filter Canopy Link Damage
open scoped Classical
variable {W : Type*} [Fintype W] {G : W → W → Prop} {k n m t f s b A M R : ℕ}

/-- Only the exceptional label may use the larger budget M. -/
def Estimate (G : W → W → Prop) (low : Prop) (R : ℕ) :=
  ∀ (n k b A M : ℕ) (c : Fin n → Fin n → Option (Fin k)) (T : Finset (Fin n))
    (B : Finset (Option (Fin k))), Caps c T B b M → none ∉ B →
    (∀ j, j ≠ none → mass c T {j} ≤ 2*A) →
    n ≤ A → A ≤ M → b ≤ n → M*n ≤ b^3 → n^3 ≤ b^4 →
    (low → 8*A*n^2 ≤ b^4 ∧ n^4 ≤ b^5) → ¬Clean c none G → mass c T B ≤ R*b^2

theorem middle [DecidableEq W] {a : W}
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a univ) (test : Bottleneck G univ a) :
    ∃ R, Estimate G False R := by
  obtain ⟨_,E,plan,fit⟩ := recipe sym loop p test
  let d := Fintype.card W + E.card + 1
  refine ⟨coeff (span d)+4,?_⟩
  intro n k b A M c T B H out _ cap le _ cost room _ bad
  have no : ¬Guard c none d := fun h => bad (realize H.sym h plan fit le_rfl)
  have size : T.card ≤ n := by simpa using card_le_univ T
  exact medium_damage H out (size.trans (cap.trans le))
    ((Nat.mul_le_mul_left _ size).trans cost) ((Nat.pow_le_pow_left size _).trans room)
    (fun U _ => supply H.sym no U)

def Active (G : W → W → Prop) := ∀ x, ∃ y, G x y

theorem active [DecidableEq W] {a : W} (sym : ∀ x y, G x y → G y x)
    (p : Grown G a univ) : Active G := by
  intro x
  by_cases e : a = x
  · obtain ⟨b,hb,ne,_⟩ := p.constant (fun _ => ()) (fun _ _ _ _ _ _ _ => rfl)
    exact ⟨b,e ▸ p.apex.2 b hb ne⟩
  exact ⟨a,sym _ _ (p.apex.2 _ (mem_univ _) e)⟩

omit [Fintype W] in
theorem single {low : Prop} (rule : Estimate G low R) (use : Active G) (loop : ∀ x, ¬ G x x)
    (c : Fin n → Fin n → Fin k) (S : Finset (Fin n)) (B F : Finset (Fin k))
    (H : Caps c S B b A) (cap : n ≤ A) (bn : b ≤ n)
    (cost : A*n ≤ b^3) (room : n^3 ≤ b^4) (extra : low → 8*A*n^2 ≤ b^4 ∧ n^4 ≤ b^5)
    (lost : F.card*A*n ≤ b^3) (large : (R+2)*b^2 < mass c S B) :
    Protected c S F G := by
  let M := max A (F.card*A)
  have mn : M*n ≤ b^3 := by
    unfold M
    rcases le_total A (F.card*A) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have ms : M ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right _ H.pos
    exact (Nat.mul_le_mul_left _ bn).trans (mn.trans_eq (by ring))
  let Z (x y : Fin n) := x ∉ S ∨ y ∉ S ∨ (x ≠ y ∧ c x y ∈ F)
  have zs (x y) : Z x y ↔ Z y x := by
    unfold Z
    rw [H.sym x y,show x ≠ y ↔ y ≠ x from ne_comm,or_left_comm]
  have vol : Routes.volume S Z ≤ 2*M := by
    have eq : Routes.volume S Z = mass c S F := by
      rw [Routes.volume,mass_rows]
      refine sum_congr rfl fun x hx => congrArg Finset.card ?_
      ext y
      simp only [Book.mem_sel,mem_nbr,Z,hx,not_true_eq_false,false_or]
      by_cases hy : y ∈ S <;> simp [hy]
    rw [eq]
    apply (mass_bound c S F A (fun i _ => H.all i)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (le_max_right ..)
  have le : A ≤ M := le_max_left ..
  have hc : Caps c S B b M := ⟨H.sym,H.pos,ms,
    fun i => (H.all i).trans (Nat.mul_le_mul_left _ le),H.small⟩
  have hh := Routes.masked_caps hc zs vol
  have normal (j : Option (Fin k)) (hj : j ≠ none) :
      mass (Routes.masked c Z) S {j} ≤ 2*A := by
    cases j with
    | none => contradiction
    | some i =>
      apply le_trans _ (H.all i)
      apply card_le_card
      rintro ⟨x,y⟩ e
      obtain ⟨u,v,ne,col⟩ := mem_pairs.mp e
      by_cases h : Z x y
      · simp [Routes.masked,h] at col
      exact mem_pairs.mpr ⟨u,v,ne,by simpa [Routes.masked,h] using col⟩
  have clean : Clean (Routes.masked c Z) none G := by
    apply Classical.byContradiction
    intro failCopy
    have pay := rule n k b A M (Routes.masked c Z) S (B.image some) hh (by simp) normal cap le bn mn room extra failCopy
    have h := Routes.masked_loss c Z S B
    linarith only [pay,h,large,vol,ms]
  obtain ⟨g,inj,diff,safe⟩ := clean
  have ok (x y) (e : G x y) : ¬Z (g x) (g y) :=
    fun h => safe x y e (by simp [Routes.masked,h])
  refine ⟨g,inj,?_,?_,?_⟩
  · intro x
    obtain ⟨y,e⟩ := use x
    exact of_not_not fun h => ok x y e (.inl h)
  · intro x y xy i j ij eq
    exact diff x y xy i j ij (by simp only [Routes.masked,if_neg (ok x y xy),if_neg (ok i j ij),eq])
  intro x y xy col
  by_cases ne : g x = g y
  · exact loop y ((inj ne) ▸ xy)
  exact ok x y xy (.inr (.inr ⟨ne,col⟩))

def Stock (G : W → W → Prop) (k n s t : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
    ∀ m f : ℕ, m+f ≤ s → ∀ (U : Finset (Fin n)) (F : Finset (Fin k)),
      U.card ≤ t → F.card ≤ f → Protected c (univ \ U) F (many G m)

noncomputable def divi (R : ℕ) (W : Type*) [Fintype W] : ℕ := (16*(R+4))^2*(Fintype.card W+1)^2

set_option maxHeartbeats 1800000 in
theorem stock {low : Prop} (rule : Estimate G low R) (use : Active G)
    (loop : ∀ x, ¬ G x x)
    (hk : 4*(R+4) ≤ k) (nk : 2*k ≤ n) (pos : 1 ≤ s)
    (cube : s*n^3*(divi R W)^3 ≤ k^4)
    (extra : low → n^4*(divi R W)^4 ≤ k^5)
    (cut : divi R W*t*n ≤ k^2) : Stock G k n s t := by
  let L := R+4
  let P := 8*L
  let V := (Fintype.card W+1)^2
  let J := divi R W
  have vp : 1 ≤ V := show 0 < _ from by unfold V;positivity
  have lp : 1 ≤ L := by unfold L;omega
  have pp : 1 ≤ P := by unfold P;omega
  have kp : 1 ≤ k := by omega
  have jp : 1 ≤ J := show 0 < _ from by unfold J divi;positivity
  have jl : (16*L)^2 ≤ J := Nat.le_mul_of_pos_right _ vp
  have eq : J = 4*P^2*V := by unfold J divi P V L;ring
  have cc : n^3*J^3 ≤ k^4 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)).trans cube
  have plan := range_budget 0 L k n lp hk (by simp) nk
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left jl 3)).trans cc)
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,cost,cap,room,_,rel,eqA,many'⟩ := plan
  change k ≤ P*b at rel
  have bn : b ≤ n := by
    have bnd : b ≤ k := by
      have v := sum_le_sum wb
      have size : B.card ≤ k := by simpa using card_le_univ B
      rw [sum_const,smul_eq_mul] at v
      apply Nat.le_of_mul_le_mul_right _ bp
      exact ((show b*b ≤ L*b^2 by rw [←sq]; exact Nat.le_mul_of_pos_left _ lp).trans
        (many'.le.trans v)).trans (Nat.mul_le_mul_right _ size)
    omega
  have ak : A*k ≤ 2*n^2 := by
    rw [eqA,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (n^2) k
    have u := (show k ≤ n by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    omega
  have j2 : P^2 ≤ J := by rw [eq];exact (show P^2 ≤ 4*P^2 by omega).trans (Nat.le_mul_of_pos_right _ vp)
  have j3 : 2*V*P^3 ≤ J^3 := by
    have a : 2*V*P ≤ J := by
      rw [eq]
      linarith only [Nat.mul_le_mul_right V (Nat.le_self_pow (by decide : 2 ≠ 0) P),Nat.zero_le (V*P)]
    have p := (Nat.le_self_pow (by decide : 2 ≠ 0) P).trans j2
    exact (show 2*V*P^3=2*V*P*P^2 by ring).le.trans
      ((Nat.mul_le_mul a (Nat.pow_le_pow_left p 2)).trans_eq (by ring))
  have lost : s*V*A*n ≤ b^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos pp 3) kp)
    calc
      _ = s*V*n*P^3*(A*k) := by ring
      _ ≤ s*V*n*P^3*(2*n^2) := Nat.mul_le_mul_left _ ak
      _ = s*n^3*(2*V*P^3) := by ring
      _ ≤ s*n^3*J^3 := Nat.mul_le_mul_left _ j3
      _ ≤ k^4 := cube
      _ = k^3*k := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rel 3)).trans_eq (by ring)
  have lowcost (hl : low) : 8*A*n^2 ≤ b^4 ∧ n^4 ≤ b^5 := by
    refine ⟨?_,?_⟩
    swap
    ·
      apply Nat.le_of_mul_le_mul_right _ (pow_pos pp 5)
      have a : P^5 ≤ J^4 := by
        apply le_trans _ (Nat.pow_le_pow_left j2 4)
        rw [← pow_mul]
        exact pow_le_pow_right₀ pp (by decide)
      exact (Nat.mul_le_mul_left _ a).trans ((extra hl).trans
        ((Nat.pow_le_pow_left rel 5).trans_eq (by ring)))
    have j4 : 16*P^4 ≤ J^4 := by
      rw [show 16*P^4=(2*P)^4 by ring]
      exact Nat.pow_le_pow_left (by
        rw [eq]
        exact (show 2*P ≤ 4*P^2 by have := Nat.le_self_pow (by decide : 2 ≠ 0) P;omega).trans
          (Nat.le_mul_of_pos_right _ vp)) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos pp 4) kp)
    calc
      _ = 8*n^2*P^4*(A*k) := by ring
      _ ≤ 8*n^2*P^4*(2*n^2) := Nat.mul_le_mul_left _ ak
      _ = n^4*(16*P^4) := by ring
      _ ≤ n^4*J^4 := Nat.mul_le_mul_left _ j4
      _ ≤ k^5 := extra hl
      _ = k^4*k := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rel 4)).trans_eq (by ring)
  have tpay : t*n ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pp 2)
    calc
      _ ≤ J*(t*n) := Nat.mul_le_mul_right _ j2
      _ ≤ k^2 := by rw [←mul_assoc];exact cut
      _ ≤ _ := (Nat.pow_le_pow_left rel 2).trans_eq (by ring)
  have spay : s*V*n ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right _ bp
    exact (show s*V*n*b=s*V*b*n by ring).le.trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bn.trans cap))).trans
        (lost.trans_eq (by ring)))
  refine ⟨w,ws,any_budget kp w ws,?_⟩
  intro c hc m f split U F tu ff
  apply packB
  intro X Y hx hy
  let D := U ∪ X
  let Q := F ∪ Y
  have dx : D.card ≤ t+s*V := (card_union_le ..).trans (Nat.add_le_add tu
    (hx.trans (Nat.mul_le_mul (by omega : m-1 ≤ s)
      ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))))
  have fq : Q.card ≤ s*V := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (ff.trans (Nat.le_mul_of_pos_right _ vp))
      (hy.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.pow_le_pow_left (Nat.le_succ _) _)))).trans
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have H : Caps c univ B b A := ⟨hc.1,bp,ba,
    fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
    fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have total : mass c univ B = 2*∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  have drop := remove_loss H _ Subset.rfl D ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero,card_univ,Fintype.card_fin] at drop
  apply single rule use loop c (univ \ D) B Q (H.sub sdiff_subset Subset.rfl) cap bn cost room
    lowcost ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ fq)).trans lost)
  change mass c univ B ≤ mass c (univ \ D) B + 2*D.card*n at drop
  unfold L at many'
  linarith only [drop,total,many',Nat.mul_le_mul_right n dx,tpay,spay,Nat.zero_le (R*b^2)]

end Rainbow.Scar
