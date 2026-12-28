import Rainbow.Model
import Rainbow.Simultaneous
import Rainbow.UpperCuts
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
A set of forbidden colours can finance gaps in a prescribed realisation.
For m surviving colours we need only (m-1).choose 2 edges in the forbidden palette.
-/
noncomputable section
namespace Rainbow.Damage
open Finset

variable {k n : ℕ}

/-- Pack demands into the distinct star sizes 0,...,n-1.
Each bin has a single owner, and an owner may leave space unused. -/
theorem star_capacity {C : Type*} [DecidableEq C] (d : C)
    (I : Finset C) (w : C → ℕ) (budget : (I.card-1).choose 2 + ∑ i ∈ I, w i ≤ n.choose 2) :
    ∃ f : ℕ → C, ∀ i ∈ I, w i ≤ ∑ x ∈ range n, if f x = i then x else 0 := by
  induction n generalizing I w with
  | zero =>
    refine ⟨fun _ => d, fun i hi => ?_⟩
    have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
    have hz : Nat.choose 0 2 = 0 := rfl
    omega
  | succ n ih =>
    by_cases he : I.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image I w he
      have step (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
        simp [Nat.choose_succ_succ,add_comm]
      rw [step] at budget
      let v : C → ℕ := fun j => if j = i then w i - n else w j
      let J := I.erase i
      have whole : (∑ j ∈ J, w j) + w i = ∑ j ∈ I, w j := sum_erase_add _ _ hi
      have rest : ∃ f : ℕ → C, ∀ j ∈ I,
          v j ≤ ∑ x ∈ range n, if f x = j then x else 0 := by
        by_cases full : n ≤ w i
        · apply ih
          have same : ∑ j ∈ J, v j = ∑ j ∈ J, w j :=
            sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
          have bill : (∑ j ∈ J, v j) + v i = ∑ j ∈ I, v j := sum_erase_add _ _ hi
          rw [same,show v i = w i - n by simp [v]] at bill
          omega
        have card : J.card+1 = I.card := card_erase_add_one hi
        rw [← card,Nat.add_sub_cancel] at budget
        have diff : J.card.choose 2 = (J.card-1).choose 2 + (J.card-1) := by
          cases J.card with
          | zero => rfl
          | succ a => simpa using step a
        have enough : (J.card-1).choose 2 + ∑ j ∈ J, w j ≤ n.choose 2 := by
          by_cases close : n ≤ (J.card-1) + w i
          · omega
          have bound : ∑ j ∈ J, w j ≤ J.card * (n-J.card) := by
            have h : (∑ j ∈ J, w j) ≤ ∑ _j ∈ J, (n-J.card) := by
              apply sum_le_sum
              intro j hj
              have := top j (mem_erase.mp hj).2
              omega
            simpa using h
          have cut := Cuts.cross J.card (n-J.card)
          rw [Nat.add_sub_of_le (show J.card ≤ n by omega)] at cut
          unfold Cuts.edges at cut
          omega
        obtain ⟨f,hf⟩ := ih J w enough
        refine ⟨f,fun j hj => ?_⟩
        by_cases eq : j = i
        · simp [v,eq,Nat.sub_eq_zero_of_le (le_of_not_ge full)]
        simpa [v,eq] using hf j (mem_erase.mpr ⟨eq,hj⟩)
      obtain ⟨f,hf⟩ := rest
      refine ⟨fun x => if x = n then i else f x,fun j hj => ?_⟩
      simp only [sum_range_succ,if_true]
      have low : (∑ x ∈ range n, if (if x = n then i else f x) = j then x else 0) =
          ∑ x ∈ range n, if f x = j then x else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [if_neg (mem_range.mp hx).ne]
      rw [low]
      have a := hf j hj
      by_cases eq : i = j
      · subst j
        rw [if_pos rfl]
        simp only [v,if_true] at a
        omega
      rw [if_neg eq, add_zero]
      simpa [v,Ne.symm eq] using a
    exact ⟨fun _ => d,fun _ hi => (he ⟨_,hi⟩).elim⟩

/-- Each allowed colour trims its assigned positions to the exact quota.
The unclaimed positions can then be assigned arbitrarily to the forbidden palette. -/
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

/-- The incident edges directed towards smaller vertices form a star of size x. -/
private theorem star_count (f : ℕ → Fin k) (i : Fin k) :
    ((((univ : Finset (Fin n)) ×ˢ univ).filter fun p => p.1 < p.2).filter
      (fun p => f p.2.val = i)).card =
    ∑ x ∈ range n, if f x = i then x else 0 := by
  rw [filter_filter,card_filter,sum_product,sum_comm,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro x _
  have low : univ.filter (fun y : Fin n => y < x) = Iio x := by ext y; simp
  by_cases hi : f x.val = i
  · simp only [hi,and_true,if_true]
    rw [← card_filter,low,Fin.card_Iio]
  simp [hi]

/-- A forbidden palette with mass at least the triangular number immediately below
the one for the surviving colour count allows a realisation in which the surviving edges at each vertex
towards smaller vertices all have one colour. -/
theorem sharp_colour_converse (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (F : Finset (Fin k)) (big : (k - F.card - 1).choose 2 ≤ ∑ i ∈ F, w i) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ x y z, y < x → z < x → c x y ∉ F → c x z ∉ F → c x y = c x z := by
  have bill : (Fᶜ.card-1).choose 2 + ∑ i ∈ Fᶜ, w i ≤ n.choose 2 := by
    rw [card_compl,Fintype.card_fin,← ws,← sum_add_sum_compl F w]
    exact Nat.add_le_add_right big _
  obtain ⟨f,hf⟩ := star_capacity ⟨0,hk⟩ Fᶜ w bill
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
  obtain ⟨g,hg,own⟩ := trim_capacity hk U w (ws.trans count.symm) F (fun p => f p.2.val)
    (fun i hi => (hf i (mem_compl.mpr hi)).trans_eq (star_count f i).symm)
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
  · have stable (x y : Fin n) (lt : y < x) (ok : c x y ∉ F) : c x y = f x.val := by
      have val : c x y = g (y,x) := by simp [c,min_eq_right lt.le,max_eq_left lt.le]
      rw [val] at ok ⊢
      exact own (y,x) (by simp [U,lt]) ok
    exact fun x y z hy hz a b => (stable x y hy a).trans (stable x z hz b).symm


/-- On every cycle the largest vertex has two incident edges pointing downwards. -/
theorem ordered_no_ring {c : Fin n → Fin n → Fin k} {F : Finset (Fin k)}
    (sym : ∀ x y, c x y = c y x)
    (rule : ∀ x y z, y < x → z < x → c x y ∉ F → c x z ∉ F → c x y = c x z)
    (l : ℕ) (hl : 3 ≤ l) : ¬ RingIn c univ F l := by
  rintro ⟨a,cl,inj,diff,live⟩
  obtain ⟨p,hp,top⟩ := exists_max_image (range l) a
    ⟨0,mem_range.mpr (by omega)⟩
  have pl := mem_range.mp hp
  let r := if p = 0 then l-1 else p-1
  have rr : r ∈ range l := mem_range.mpr (by unfold r; split <;> omega)
  have rp : r ≠ p := by unfold r; split <;> omega
  have back : a (r+1) = a p := by
    unfold r
    split
    · rename_i eq
      rw [Nat.sub_add_cancel (show 1 ≤ l by omega),cl,eq]
    rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have before : a r < a p := (top r rr).lt_of_ne (fun e => rp (inj rr hp e))
  have after : a (p+1) < a p := by
    by_cases last : p+1 = l
    · rw [last,cl]
      have hz : 0 ∈ range l := mem_range.mpr (by omega)
      exact (top 0 hz).lt_of_ne fun e => (show 0 ≠ p by omega) (inj hz hp e)
    have hn : p+1 ∈ range l := mem_range.mpr (by omega)
    exact (top _ hn).lt_of_ne fun e => (show p+1 ≠ p by omega) (inj hn hp e)
  apply rp
  apply diff rr hp
  have good := (live r (mem_range.mp rr)).2
  change c (a r) (a (r+1)) = c (a p) (a (p+1))
  rw [back,sym (a r) (a p)] at good ⊢
  exact rule _ _ _ before after good (live p pl).2

/-- At least n surviving colours with quota one force an actual rainbow cycle. -/
theorem unit_cycle (hn : 1 ≤ n) {w : Fin k → ℕ}
    (F : Finset (Fin k)) (many : n ≤ Fᶜ.card)
    (units : ∀ i ∉ F, w i = 1)
    {c : Fin n → Fin n → Fin k} (h : Matches w c) :
    ∃ l, 3 ≤ l ∧ RingIn c univ F l := by
  let G := fun x y : Fin n => x ≠ y ∧ c x y ∈ Fᶜ
  have sym (x y) (g : G x y) : G y x := ⟨g.1.symm,by rw [h.1 y x]; exact g.2⟩
  have loop (x) : ¬ G x x := fun g => g.1 rfl
  have two (i) (hi : i ∈ Fᶜ) : mass c univ {i} = 2 := by
    rw [h.2,units i (mem_compl.mp hi),mul_one]
  have dense : 2*(univ : Finset (Fin n)).card ≤ Graph.twiceEdges G univ := by
    change _ ≤ ∑ x, (nbr c univ Fᶜ x).card
    rw [card_univ,Fintype.card_fin,← mass_rows,mass_sum,
      sum_congr rfl two,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ many
  obtain ⟨l,a,hl,cl,inj,live⟩ := Graph.dense_cycle sym loop
    ⟨⟨0,hn⟩,mem_univ _⟩ dense
  refine ⟨l,hl,a,cl,inj,?_,fun i hi => ⟨mem_univ _,mem_compl.mp (live i hi).2.2⟩⟩
  have pair (x y) (g : G x y) :
      pairs c univ {c x y} = {(x,y),(y,x)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · simp [g.1]
      simp [g.1.symm,h.1 y x]
    change mass c univ {c x y} ≤ _
    rw [two _ g.2]
    simp [g.1]
  intro i hi j hj eq
  have mem : (a j,a (j+1)) ∈ pairs c univ {c (a i) (a (i+1))} :=
    mem_pairs.mpr ⟨mem_univ _,mem_univ _,(live j (mem_range.mp hj)).2.1,
      mem_singleton.mpr eq.symm⟩
  rw [pair _ _ (live i (mem_range.mp hi)).2,mem_insert,mem_singleton] at mem
  rcases mem with same | rev
  · exact inj hi hj (congrArg Prod.fst same.symm)
  have edge (t : ℕ) (ht : t ∈ range l) : (a t,a (t+1)) ∈ ringEdges l a :=
    mem_image_of_mem (fun x => (a x,a (x+1))) ht
  exact (Graph.oriented (one_ring hl a cl inj).1 _ _ (edge i hi)
    (rev ▸ edge j hj)).elim

/-- One unit below the proposed reserve: one forbidden colour and m surviving
unit colours on m vertices. The length of the resulting cycle is not fixed. -/
theorem reserve_obstruction (m : ℕ) (hm : 3 ≤ m) :
    ∃ (F : Finset (Fin (m+1))) (w : Fin (m+1) → ℕ),
      F.card = 1 ∧ (∑ i, w i) = m.choose 2 ∧
      (∑ i ∈ F, w i) + 1 = (m-1).choose 2 ∧ (∀ i ∉ F, w i = 1) ∧
      (∃ c : Fin m → Fin m → Fin (m+1), Matches w c) ∧
      ∀ c : Fin m → Fin m → Fin (m+1), Matches w c → ∃ l, 3 ≤ l ∧ RingIn c univ F l := by
  let d : Fin (m+1) := ⟨0,by omega⟩
  let F : Finset (Fin (m+1)) := {d}
  let w : Fin (m+1) → ℕ := fun i => if i = d then (m-1).choose 2 - 1 else 1
  have hf : F.card = 1 := card_singleton _
  have hc : Fᶜ.card = m := by rw [card_compl,Fintype.card_fin,hf]; omega
  have units (i) (hi : i ∉ F) : w i = 1 := if_neg (mt mem_singleton.mpr hi)
  have price : (∑ i ∈ F, w i) + 1 = (m-1).choose 2 := by
    have pos : 0 < (m-1).choose 2 := Nat.choose_pos (by omega)
    simp [F,w,Nat.sub_add_cancel pos]
  have total : (∑ i, w i) = m.choose 2 := by
    have step := Cuts.stepEdges (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at step
    unfold Cuts.edges at step
    have live : ∑ i ∈ Fᶜ, w i = m := by
      rw [sum_congr rfl (fun i hi => units i (mem_compl.mp hi)),sum_const,hc,smul_eq_mul,mul_one]
    rw [← sum_add_sum_compl F w,live]
    omega
  exact ⟨F,w,hf,total,price,units,any_budget (by omega) w total,
    fun _ h => unit_cycle (by omega) F hc.ge units h⟩

/-- Exact worst-case reserve across all orders and all distributions with
m available palette positions. A forbidden colour may have zero quota. -/
theorem cycle_reserve_iff (m b : ℕ) :
    (∀ (k n : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ), (∑ i, w i) = n.choose 2 →
      ∀ F : Finset (Fin k), k - F.card = m → b ≤ ∑ i ∈ F, w i →
        ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ∀ l, 3 ≤ l → ¬ RingIn c univ F l)
    ↔ (m-1).choose 2 ≤ b := by
  constructor
  · intro h
    by_contra! less
    have hm : 3 ≤ m := by
      by_contra! small
      rw [Nat.choose_eq_zero_of_lt (show m-1 < 2 by omega)] at less
      omega
    obtain ⟨F,w,hf,total,price,_,_,force⟩ := reserve_obstruction m hm
    obtain ⟨c,hc,avoid⟩ := h (m+1) m (by omega) w total F (by omega) (by omega)
    obtain ⟨l,hl,ring⟩ := force c hc
    exact avoid l hl ring
  · intro hb k n hk w ws F eq big
    obtain ⟨c,hc,rule⟩ := sharp_colour_converse hk w ws F (by rw [eq]; exact hb.trans big)
    exact ⟨c,hc,ordered_no_ring hc.1 rule⟩

end Rainbow.Damage

