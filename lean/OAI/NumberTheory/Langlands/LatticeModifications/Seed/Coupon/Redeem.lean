module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Coupon

import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Redeeming a coupon
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed.Coupon

open CategoryTheory.Langlands Combinatorics.Langlands
open Rates
open scoped Ac

variable {G I : Type*} [Fintype G] [Fintype I]

section Bookkeeping

variable {X Y : Type*} [Lattice X] [OrderBot X] [Lattice Y] [OrderBot Y]

open Classical

private def packet (s : Finset (G × I)) (g : G) : Finset (G × I) :=
  s.filter (fun i => g = i.1)

variable [Ranked X] [Ranked Y]

private lemma book {m per charge : ℝ} (hm : 0 ≤ m)
    (hi : G × I → X) (low : X) (own : G × I → Y) (D : G → Y)
    (hper : ∀ g, per ≤ gap (Finset.univ.sup fun i => own (g,i)) (D g))
    (step : ∀ s i,
      m * gap (own i) ((packet s i.1).sup own ⊔ D i.1) ≤
        gap (hi i) (s.sup hi ⊔ low) + charge) :
    m * (Fintype.card G * per) ≤
      gap (Finset.univ.sup hi) low + Fintype.card (G × I) * charge := by
  let f s g := gap ((packet s g).sup own) (D g)
  suffices hh : ∀ s, m * ∑ g, f s g ≤ gap (s.sup hi) low + s.card * charge by
    refine le_trans ?_ (hh Finset.univ)
    refine mul_le_mul_of_nonneg_left ?_ hm
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g _ => le_trans (hper g) (gap_mono_left ?_ _)
    exact Finset.sup_le fun i _ => Finset.le_sup (by simp [packet])
  intro s
  induction s using Finset.induction_on with
  | empty => simp [f, packet, gap_bot_left]
  | insert i s hi ih =>
    let d := gap (own i) ((packet s i.1).sup own ⊔ D i.1)
    have e g : f (insert i s) g = (if g = i.1 then d else 0) + f s g := by
      dsimp [f,packet]
      rw [Finset.filter_insert]
      split
      · subst g
        rw [Finset.sup_insert, gap_chain]
        rfl
      · rw [zero_add]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq' _ i.1 (fun _ => d)]
    rw [ite_eq_left (Finset.mem_univ _), mul_add, Finset.card_insert_of_notMem hi,
      Finset.sup_insert, gap_chain, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (step s i) ih).trans_eq (by ring)

end Bookkeeping

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C] {X : C}

open Depths in
private lemma through_punch {x y : Sb X} {t d k : ℝ}
    (ht : 0 < t) (hd : 0 ≤ d) (hy : y ≤ spend d x)
    (hk : k * t ≤ through y t) : k * d ≤ through x d := by
  -- Through y ≤ through (spend d x); spend derivative dominated by secant
  have e : through (spend d x) t = through x (d+t) - through x d := by
    simp only [through, gap, inf_eq_right.mpr (spend_le ..)]
    rw [← spend_add ht.le hd, add_comm t]
    ring
  have h : k * t ≤ through (spend d x) t := by
    refine hk.trans ?_
    simp only [through_ker]
    exact rk_mono (inf_le_inf hy le_rfl)
  rw [e, through_h, through_h] at h
  rw [through_h]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) ((len C).profile_mul_le_h _ hd)
  have e' := h.trans ((len C).diff_le_profile_mul _ (le_add_of_nonneg_right ht.le))
  rw [add_sub_cancel_left] at e'
  exact le_of_mul_le_mul_right e' ht

variable [SemTensor C] [TailTensor C]
variable {q : Coupon G}
  {A : FB C} {H p K err m slip toll : ℝ} {x : G × I → Sb (win H A)}
  {w : G × I → Sb X}

-- Pay for raising entry i via a single-entry high array.
omit [TailTensor C] in
private lemma one_pay {r : G × I → Sb (win H A)} (wage : q.Stakes H w m slip toll)
    (i : G × I) (hi : Sb (win H A))
    (hr : ∀ j, thick (r j) ≤ p) (hh : thick hi ≤ p) :
    m * gap (spend (q.fee i.1 i.1) hi)
          (Finset.univ.sup fun j => spend (q.fee i.1 j.1) (r j)) ≤
      gap ((w i).tensor hi) (Finset.univ.sup fun j => (w j).tensor (r j)) +
      m * p * (slip + Fintype.card (G × I) * (2 * toll)) := by
  classical
  obtain ⟨u,hu,pay⟩ := wage.pays i
  let v j := if j = i then hi else ⊥
  let lo := spend (q.fee i.1 i.1) hi
  let hi' := Finset.univ.sup fun j => spend (u j) (v j)
  have cost : gap lo hi' ≤ p * slip := by
    have hl : spend slip lo ≤ hi' := by
      have h : spend (u i) hi ≤ hi' := by
        simpa [v] using Finset.le_sup (f := fun j => spend (u j) (v j)) (Finset.mem_univ i)
      apply le_trans _ h
      unfold lo
      rw [← spend_add wage.slide (q.fee_nn ..), add_comm slip]
      exact spend_anti hu hi
    refine (gap_anti_right hl _).trans ?_
    rw [← through]
    simpa only [max_eq_left wage.slide] using
      through_cap (s := lo) ((thick_mono (spend_le ..)).trans hh) slip
  have hc : (Finset.univ.sup fun j => (w j).tensor (v j)) ≤ (w i).tensor hi := by
    refine Finset.sup_le fun j _ => ?_
    unfold v
    split
    · subst j; exact le_rfl
    · rw [Sb.tensor_bot]
      exact bot_le
  have budget : ∑ j, (thick (r j) + thick (v j)) ≤
      Fintype.card (G × I) * (p+p) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => add_le_add (hr j) ((thick_mono ?_).trans hh)
    unfold v
    split
    · exact le_rfl
    · exact bot_le
  refine (mul_le_mul_of_nonneg_left (gap_triangle lo hi' _) wage.mass).trans ?_
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left cost wage.mass)
    ((pay A r v).trans (add_le_add (gap_mono_left hc _)
      (mul_le_mul_of_nonneg_left budget (mul_nonneg wage.mass wage.noise))))).trans_eq (by ring)


private lemma many_pay (tr : q.Trial x p K err) (wage : q.Stakes H w m slip toll) :
    m * (Fintype.card G * (p * K * q.step)) ≤
      through (Finset.univ.sup fun i => (w i).tensor (spend (q.down i.1) (x i))) q.step
      + Fintype.card (G × I) * (m * p * (slip + Fintype.card (G × I) * (err + 2 * toll))) := by
  classical
  choose D hush wins using tr.gain
  let own (i : G × I) := spend (q.plus i.1 i.1) (x i)
  let hi (i : G × I) := spend (q.down i.1) (x i)
  let low i := spend q.step (hi i)
  let hight i := (w i).tensor (hi i)
  simp only [through, spend_sup, ← tensor_spend_right]
  let wholeLow := Finset.univ.sup fun i => (w i).tensor (low i)
  refine book wage.mass hight wholeLow own D wins ?_
  intro s i
  let r j := if j ∈ s then hi j else low j
  let floor := (packet s i.1).sup own ⊔ D i.1
  let recv j := spend (q.fee i.1 j.1) (r j)
  have after j : spend (q.fee i.1 j.1) (hi j) = spend (q.plus i.1 j.1) (x j) :=
    (spend_add (q.fee_nn ..) (q.down_nn _) _).symm
  have mute (j : G × I) : gap (recv j) floor ≤ p*err := by
    classical
    have hj := hush i.1 j
    unfold mute at hj
    unfold recv r
    split
    · next h =>
        rw [after]
        by_cases e : i.1 = j.1
        · have le : spend (q.plus i.1 j.1) (x j) ≤ floor := by
            apply le_sup_of_le_left
            exact le_trans (show spend (q.plus i.1 j.1) (x j) ≤ own j by rw [e])
              (Finset.le_sup (by simp [packet, e, h]))
          rw [gap_eq_zero.mpr le]
          exact mul_nonneg tr.mass tr.noise
        · rw [ite_eq_right e, add_zero] at hj
          exact (gap_anti_right le_sup_right _).trans hj
    · refine (gap_anti_right le_sup_right _).trans ((gap_mono_left ?_ _).trans hj)
      unfold low hi plus
      rw [← spend_add q.step_pos.le (q.down_nn _), ← spend_add (q.fee_nn ..)
        (add_nonneg q.step_pos.le (q.down_nn _))]
      apply spend_anti
      split <;> linarith only [q.step_pos]
  have leak : gap (Finset.univ.sup recv) floor ≤ Fintype.card (G × I) * (p*err) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (gap_sup_left ..).trans (Finset.sum_le_sum fun _ _ => mute _)
  let act j := (w j).tensor (r j)
  have le : s.sup hight ⊔ wholeLow ≤ Finset.univ.sup act := by
    refine sup_le (Finset.sup_le fun j hj => ?_) (Finset.sup_le fun j hj => ?_)
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
      unfold hight act r
      rw [ite_eq_left hj]
    · refine le_trans ?_ (Finset.le_sup hj)
      refine Sb.tensor_mono le_rfl ?_
      unfold r
      split
      · exact spend_le ..
      · exact le_rfl
  have cap j : thick (hi j) ≤ p := (thick_mono (spend_le ..)).trans (tr.cap _)
  have cap' j : thick (r j) ≤ p := by
    unfold r
    split
    · exact cap _
    · exact (thick_mono (spend_le ..)).trans (cap _)
  have g := one_pay wage i (hi i) cap' (cap i)
  rw [after i] at g
  apply (mul_le_mul_of_nonneg_left (gap_triangle _ (Finset.univ.sup recv) _) wage.mass).trans
  rw [mul_add]
  exact (add_le_add (g.trans (add_le_add (gap_anti_right le (hight i)) le_rfl))
    (mul_le_mul_of_nonneg_left leak wage.mass)).trans_eq (by ring)

/-- The final coupon. `d` is the gap between the final price (window width)
and the price through which we test for the gain. -/
theorem redeem (tr : q.Trial x p K err) (wage : q.Stakes H w m slip toll)
    {δ : ℝ} (bal : q.Balanced I K err slip toll δ)
    {d : ℝ} (hd : 0 ≤ d) (reach : ∀ g, d ≤ q.down g) :
    ((1-δ) * (Fintype.card G * K * p * m)) * d ≤
      through (Finset.univ.sup fun i => (w i).tensor (x i)) d := by
  let y := Finset.univ.sup fun i => (w i).tensor (spend (q.down i.1) (x i))
  apply through_punch (y := y) q.step_pos hd
  · rw [spend_sup]
    refine Finset.sup_mono_fun fun i _ => ?_
    rw [tensor_spend_right]
    exact spend_anti (reach _) _
  · let z := slip + Fintype.card (G × I) * (err + 2 * toll)
    have slack : Fintype.card (G × I) * (m * p * z) ≤
        (Fintype.card G * m * p) * (δ * K * q.step) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left bal
        (mul_nonneg (mul_nonneg (by positivity) wage.mass) tr.mass))
      change _ ≤ _ * (Fintype.card I * z)
      rw [Fintype.card_prod, Nat.cast_mul]
      exact le_of_eq (by ring)
    have b := (many_pay tr wage).trans (add_le_add le_rfl slack)
    exact (le_of_eq (by ring)).trans (sub_le_iff_le_add.mpr b)

end OAI.NumberTheory.Langlands.LatticeModifications.Seed.Coupon
