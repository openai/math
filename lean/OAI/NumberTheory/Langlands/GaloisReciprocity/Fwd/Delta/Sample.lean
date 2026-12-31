module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Tariff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Sample payment

For a single tariff and a measured sample (intersections of
specializations), prove two inequalities:

* `payment`: From cheapness of a probe and tightness of the cost of
  paying for it, deduce a bound on sampled overlaps under the probe,
  relative to a cheap second argument. Uses two bonus inequalities, the
  second controlling the shadow not seen by the bonus in the first.
* `backfill`: For the proof of probe tightness itself; use a sample
  with the overlap exhausting a cheap second argument to reduce the
  problem to the join.

Here the cheapness (small invoice) can be via approximations in rank
distance. Everything quantitative with Lipschitz rates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

/-- Abstract sample overlap data. `total` the total sample depth (normalized),
`overlap` the normalized length sum of intersections. -/
structure Sample (L : Type*) where
  total : ℝ
  overlap : L → L → ℝ

namespace Sample

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Laws of a sample, including the submodularity bonus for the price. -/
structure Good (s : Sample L) (c : Tariff L) : Prop where
  nonneg : 0 ≤ s.total
  lower (x y : L) : s.total * rk (x ⊓ y) ≤ s.overlap x y
  left (x x' y : L) : s.overlap x y ≤ s.overlap x' y + s.total * gap x x'
  right (x y y' : L) : s.overlap x y ≤ s.overlap x y' + s.total * gap y y'
  shadow {u x} (h : u ≤ x) (y : L) :
    s.overlap u y ≤ s.overlap x y - s.total * rk (x ⊓ y) + s.overlap u (x ⊓ y)
  bonus {x y} (hx : c.adm x) (hy : c.adm y) :
    c.price (x ⊔ y) + c.price (x ⊓ y) + s.overlap x y - s.total * rk (x ⊓ y) ≤
      c.price x + c.price y

namespace Good

variable {s : Sample L} {c : Tariff L} (hs : s.Good c)
include hs

/-- Double use of submodularity bonus on replacements `x,y,z` of
the test `u`, low cut `v` and probe `h`. -/
private theorem doubleBonus (hc : c.Regular) {h u v x y z : L}
    (hu : u ≤ h) (hx : c.adm x) (hy : c.adm y) (hz : c.adm z) :
    s.overlap u v + c.price (x ⊔ y) + c.price (z ⊔ x ⊓ y) +
      c.price (z ⊓ (x ⊓ y)) ≤
        c.price x + c.price y + c.price z +
          s.total * (gap u x + gap v y + gap h z + rk (z ⊓ y)) := by
  have hy' := hs.left u (u ⊓ x) y
  have hu' : gap u (u ⊓ x) = gap u x := by rw [gap, ← inf_assoc, inf_idem, gap]
  rw [hu'] at hy'
  have hgap : gap (u ⊓ x) z ≤ gap h z :=
    gap_mono_left (inf_le_left.trans hu) z
  have hr : rk (z ⊓ (x ⊓ y)) ≤ rk (z ⊓ y) := rk_mono (inf_le_inf le_rfl inf_le_right)
  linear_combination
    hs.right u v y + hy' + hs.shadow (inf_le_right (a := u) (b := x)) y +
    hs.bonus hx hy + hs.left (u ⊓ x) z (x ⊓ y) + hs.bonus hz (hc.inf hx hy) +
    mul_le_mul_of_nonneg_left hgap hs.nonneg + mul_le_mul_of_nonneg_left hr hs.nonneg

/-- Payment inequality for a probe `h`, test `u` inside the probe, and a
low cut `v` disjoint from the probe. -/
theorem payment [CutOK L] (hc : c.Regular) {h u v : L} {t : ℝ} (ht : 0 ≤ t)
    (hu : u ≤ h) (hv : h ⊓ v = ⊥) :
    s.overlap u v + c.pay t (u ⊔ v) + c.pay t h ≤
      c.pay (t + s.total) u + c.invoice (t + s.total) v + c.invoice (t + s.total) h := by
  refine hc.le_add_invoice fun z hz => ?_
  rw [add_right_comm (c.pay (t + s.total) u)]
  refine hc.le_add_invoice fun y hy => ?_
  rw [add_assoc (c.pay (t + s.total) u), add_comm (c.pay (t + s.total) u)]
  refine hc.le_add_pay fun x hx => ?_
  have h₁ : c.pay t (u ⊔ v) ≤ c.price (x ⊔ y) + t * (gap u x + gap v y) :=
    (hc.pay_le ht _ (hc.sup hx hy)).trans <| add_le_add le_rfl <|
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (gap_nonneg ..)).trans
        (gap_sup_add_gap_inf ..)) ht
  have h₂ : c.pay t h ≤ c.price (z ⊔ x ⊓ y) + t * gap h z :=
    (hc.pay_le ht h (hc.sup hz (hc.inf hx hy))).trans <|
      add_le_add le_rfl <| mul_le_mul_of_nonneg_left (gap_anti_right le_sup_left _) ht
  have h₃ : rk (z ⊓ y) ≤ gap z h + gap y v := by
    have := (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf z y h v)
    rwa [hv, gap, inf_bot_eq, rk_bot, sub_zero] at this
  have h₄ : 0 ≤ c.price (z ⊓ (x ⊓ y)) :=
    (rk_nonneg _).trans (hc.rk_le (hc.inf hz (hc.inf hx hy)))
  unfold rdist
  linear_combination
    hs.doubleBonus (v := v) hc hu hx hy hz + h₁ + h₂ + h₄ +
    mul_le_mul_of_nonneg_left h₃ hs.nonneg +
    mul_nonneg ht (add_nonneg (gap_nonneg z h) (gap_nonneg y v))

/-- Backfill one cheap low cut `v` that fits *in the sample* into `h`.
Used to lower bound the payment for any `u` containing `h`.
Take rebate `r` near 1. -/
theorem backfill [CutOK L] (hc : c.Regular) {h u v : L} {t r : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hr'' : r ≤ s.total)
    (hu : h ≤ u) (hv : s.total * rk v ≤ s.overlap h v) :
    c.pay t (u ⊔ v) + r * rk v ≤ c.pay (t + 1) u + c.invoice (t + 1) v := by
  refine hc.le_add_invoice fun y hy => ?_
  rw [add_comm (c.pay (t + 1) u)]
  refine hc.le_add_pay fun x hx => ?_
  have hl : r * (rk v - gap u x - gap v y - rk (x ⊓ y)) ≤
      s.overlap x y - s.total * rk (x ⊓ y) := by
    rcases le_total (rk v - gap u x - gap v y - rk (x ⊓ y)) 0 with h' | h'
    · exact (mul_nonpos_of_nonneg_of_nonpos hr h').trans (sub_nonneg.mpr (hs.lower x y))
    refine (mul_le_mul_of_nonneg_right hr'' h').trans ?_
    linear_combination
      hv + hs.left h x v + hs.right x v y +
      mul_le_mul_of_nonneg_left (gap_mono_left hu x) hs.nonneg
  unfold rdist
  linear_combination
    hl + hs.bonus hx hy + hc.rk_le (hc.inf hx hy) + hc.pay_le ht (u ⊔ v) (hc.sup hx hy) +
    mul_le_mul_of_nonneg_left (gap_sup_add_gap_inf u v x y) ht +
    mul_nonneg ht (gap_nonneg (u ⊓ v) (x ⊓ y)) +
    mul_le_mul_of_nonneg_right hr'
      (add_nonneg (rk_nonneg (x ⊓ y)) (add_nonneg (gap_nonneg u x) (gap_nonneg v y))) +
    mul_nonneg (add_nonneg ht zero_le_one) (gap_nonneg y v)

end Good

/-- Backfill many low cuts to obtain a lower bound for the allowable
payment for high `h`. -/
theorem backfill_many [CutOK L] {c : Tariff L} (hc : c.Regular)
    {ι : Type*} (a : Finset ι) (v : ι → L) {h : L} {r t : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : ∀ i ∈ a, ∃ s : Sample L, s.Good c ∧ r ≤ s.total ∧
      s.total * rk (v i) ≤ s.overlap h (v i))
    (ht : 1 + a.card ≤ t) :
    rk (a.sup v) ≤ c.pay t h + ∑ i ∈ a, (c.invoice t (v i) - r * rk (v i)) := by
  classical
  have aux : ∀ u : L, h ≤ u →
      rk (u ⊔ a.sup v) ≤
        c.pay t u + ∑ i ∈ a, (c.invoice t (v i) - r * rk (v i)) := by
    induction a using Finset.induction_on generalizing t with
    | empty =>
      intro u _
      simp only [Finset.card_empty, Nat.cast_zero, add_zero] at ht
      simpa only [Finset.sup_empty, sup_bot_eq, Finset.sum_empty, add_zero] using hc.rk_le_pay ht u
    | @insert i a hi ih =>
      intro u hu
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at ht
      have ht' : 1 + a.card ≤ t - 1 := by linear_combination ht
      have ht0 : 0 ≤ t - 1 := (add_nonneg zero_le_one (Nat.cast_nonneg _)).trans ht'
      obtain ⟨s, hg, hr'', hv⟩ := hs i (Finset.mem_insert_self ..)
      have h₁ := hg.backfill hc ht0 hr hr' hr'' hu hv
      rw [sub_add_cancel] at h₁
      have h₂ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) ht'
        (u ⊔ v i) (hu.trans le_sup_left)
      have h₃ : (∑ j ∈ a, (c.invoice (t - 1) (v j) - r * rk (v j))) ≤
          ∑ j ∈ a, (c.invoice t (v j) - r * rk (v j)) :=
        Finset.sum_le_sum fun _ _ => sub_le_sub
          (hc.invoice_mono ht0 (sub_le_self _ zero_le_one) _) le_rfl
      rw [Finset.sup_insert, ← sup_assoc, Finset.sum_insert hi]
      linear_combination h₁ + h₂ + h₃
  exact (rk_mono le_sup_right).trans (aux h le_rfl)

end Sample
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
