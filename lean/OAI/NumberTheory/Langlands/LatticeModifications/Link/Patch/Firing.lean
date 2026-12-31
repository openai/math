module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Rent
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Shops
import Mathlib.Tactic.FieldSimp

/-!
# Paired meter widths

A through-contact test has a prescribed paired exposure, contributing
to both its tangential and its normal fee. Pad on the paired band
but without tangential billing, so that the normal fee has the prescribed
coefficients in spite of sampling overheads. This file takes as input
the **effective** costs, i.e., worker units, and a paired excess factor
(relating effective usage inferred from tangential capacity to the
actual paired job's normal capacity and charge).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (L : Patch l)

/-- Worker budget at one variant of shop. Before scaling to fraction deleted. -/
def till (d : L.Shop) : ℝ := L.shopWidth d / Fintype.card S.clock.Variant

lemma till_pos (d : L.Shop) : 0 < L.till d :=
  div_pos (shop_pos d) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Range for the effective usage of straight jobs as if without pairs.
Delete a fraction 1−a to support it. -/
def seat (s : Simplex S.clock.Panel) (d : L.Shop) : Set ℝ :=
  Set.Ioo (L.till d / 2) ((1-2*s.a)*L.till d)

variable (s : Simplex S.clock.Panel)

/-- Effective paired exposure, debited from each corresponding straight job. -/
def strike (v : Option S.clock.Panel) (i : S.clock.Panel) : ℝ :=
  s.slope L.w v i / S.clock.linkBand L.hub i

/-- Normal-only paired exposure. The factor `c` multiplies strike
when computing normal wages at tangentially paid paired jobs. -/
def padding (c : ℝ) (v : Option S.clock.Panel) (i : S.clock.Panel) : ℝ :=
  L.strike s none i - (c - 1) * L.strike s v i

variable {L} (h : L.Fit)
include h

lemma hub_basic : S.clock.Basic L.hub :=
  (shop_strict h (center h false)).basic

lemma hub_band (i) : 0 < S.clock.linkBand L.hub i :=
  S.clock.linkBand_pos ((hub_basic h).onset_slack_pos i)

lemma strike_pos (v i) : 0 < L.strike s v i :=
  div_pos (s.slope_pos _ _ _ (h.span.native.pos i)) (hub_band h i)

lemma strike_band (v i) :
    L.strike s v i * S.clock.linkBand L.hub i = s.slope L.w v i :=
  div_mul_cancel₀ _ (hub_band h i).ne'

lemma total_band (c v i) :
    (c * L.strike s v i + L.padding s c v i) * S.clock.linkBand L.hub i =
      s.slope L.w v i + s.slope L.w none i := by
  rw [← strike_band s h v, ← strike_band s h none,padding]
  ring

lemma padding_pos (ha : s.a ≤ 1) {c} (hc : c < 1+s.a/2) (v i) :
    0 < L.padding s c v i := by
  refine sub_pos.mpr ((mul_lt_mul_of_pos_right (show c-1 < s.a/2 by linarith only [hc])
    (strike_pos s h v i)).trans_le ?_)
  rw [strike,strike, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (hub_band h i).le
  exact (mul_le_mul_of_nonneg_left (s.slope_le _ v _ ha (h.span.native.pos i))
    (by linarith only [s.common])).trans_eq (by rw [Simplex.slope_none]; ring)

variable {s} (e : s.j ≤ L.aperture)
include e


lemma spendable (z i) :
    s.j / L.w i / S.clock.linkBand L.hub i ≤ L.till (center h z) / 8 := by
  rw [div_le_iff₀ (hub_band h i), div_le_iff₀ (h.span.native.pos i)]
  apply e.trans
  have fuel := S.clock.fuel_pos h.span.native.pos (hub_basic h).onset_slack_pos
  rw [till]
  refine (mul_le_mul_of_nonneg_left ?_ fuel.le).trans
    ((mul_le_mul_of_nonneg_right (S.clock.fuel_le _ _ i) (shop_pos (center h z)).le).trans_eq ?_)
  · rw [center_width]; cases z; exact min_le_left ..; exact min_le_right ..
  · ring

lemma pad_spend (z i) :
    L.strike s none i ≤ s.a * L.till (center h z) := by
  rw [strike,Simplex.slope_none, mul_comm s.j, mul_div_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((spendable h e z i).trans ?_) s.common.le
  linarith only [till_pos L (center h z)]

lemma strike_fits (ha : s.a ≤ 1) (v i) (z) {y} (hy : y ∈ L.seat s (center h z)) :
    L.strike s v i < y := by
  apply lt_of_le_of_lt _ hy.1
  refine (div_le_div_of_nonneg_right (s.slope_le _ _ _ ha (h.span.native.pos i))
    (hub_band h i).le).trans ?_
  rw [mul_div_assoc]
  linarith only [spendable h e z i,till_pos L (center h z)]

lemma strike_debit (v i c z) {y} (hy : y ∈ L.seat s (center h z)) :
    (y - L.strike s v i) + c * L.strike s v i + L.padding s c v i <
      (1-s.a)*L.till (center h z) := by
  rw [padding]
  linarith only [hy.2,pad_spend h e z i]


omit h e in
lemma seat_fits (d) {y} (hy : y ∈ L.seat s d) :
    y ∈ Set.Ioo 0 ((1-s.a)*L.till d) :=
  ⟨(half_pos (till_pos _ _)).trans hy.1,
    hy.2.trans (mul_lt_mul_of_pos_right (by linarith only [s.common]) (till_pos _ _))⟩

omit h e in
lemma inner_seat (ha : 6*s.a < 1) (d) : (1-3*s.a)*L.till d ∈ L.seat s d := by
  constructor
  · rw [← one_div_mul_eq_div]
    exact mul_lt_mul_of_pos_right (by linarith only [ha]) (till_pos _ _)
  · exact mul_lt_mul_of_pos_right (by linarith only [s.common]) (till_pos _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
