module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Node.Air
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic

/-!
# Leaf rows

Uniform marker allowance, loss estimates at front and slab.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open NumberField MT Chain
open Real hiding Angle

def Plan.l {W : Web} {K : GField} (p : Plan W K) := ⌈p.D / W.L⌉₊

namespace Node

variable {W : Web} {K : GField} {p : Plan W K}
variable (t : Node p)

def Low : Prop := t.Valid ∧ (t.k:ℝ) ≤ W.R^256

abbrev tiny := K.d * t.H / W.R^16

/-- Marker fee allowance for width rate b (0 at front, D in slab). -/
abbrev fee (b : ℝ) :=
  t.k * (b + A*p.v/8) * t.J.cost / W.c + t.tiny

/-- Row width allowance. -/
abbrev row := t.k * (p.D + A*p.v/2)

namespace Low

variable {t} (h : Low t) {m : ℕ}
include h

lemma data :
    t.Deck ∧ t.root ≤ W.R^128 ∧ log t.k ≤ 256 * r W :=
  h.1.leaf h.2

lemma row_le {w : ℝ} (hw : w ≤ p.D + 10*p.v) :
    t.farm.span t.k w ≤ t.row := by
  waterfall [h.data, hw] unfold [Farm.span, Farm.width, castWidth]

lemma marker [FineWeb W] (hm : t.Runs m) {b w : ℝ}
    (hb : b ∈ Set.Icc 0 p.D) (hw : w ∈ Set.Icc p.z (b + 10*p.v)) :
    t.farm.Leaf m (t.band m) w (t.fee b) := by
  have air := h.1.air hm
  have band := h.1.band hm
  let v := w + W.L + 1 + t.farm.u
  have buy := h.1.ok.armed.quote band h.1.ok.c h.1.x_pos
    (show 0 ≤ t.farm.fuel m by
      waterfall [h.data, hm, air] unfold [Farm.fuel, feed])
    (show 0 ≤ v by waterfall [h.data, hb, hw])
  refine ⟨h.1.crew hm (by waterfall [h.data, hb, hw]), band.narrow _,
    buy.weaken le_rfl ?_, h.1.digit.weaken hw.1⟩
  have base : taxBase W K t.X v ∈ Set.Icc 0 (b + A*p.v/16) := by
    waterfall [h.data, hb, hw] unfold [taxBase]
  have rate : t.farm.fuel m ∈ Set.Icc 0 (2*t.H) := by
    waterfall [h.data, hm, air] unfold [Farm.fuel, feed]
  waterfall [h.data, hm, air, hb, base, rate] unfold [tax]

lemma pad (hm : t.Runs m) (f) :
    t.farm.pad m f ≤ f + t.tiny := by
  rw [Farm.pad, add_assoc]
  apply add_le_add le_rfl
  exact le_trans
    (add_le_add
      (h.1.tiny (by waterfall [h.data, hm, h.1.air hm]) (by waterfall [h.data]))
      (h.1.cost hm))
    (by waterfall [h.data])

lemma slab_cost (l : ℕ) (hl : (l:ℝ) ≤ p.D + 1) :
    l * layerLoss t.X W K t.H + t.farm.pad t.k (t.fee p.D)
      ≤ t.fee p.D + 2*t.tiny := by
  waterfall [h.data, hl, h.1.layer, h.pad h.1.runs (t.fee p.D)]

lemma main :
    t.farm.main (t.band t.k) (t.fee 0)
      ≤ t.fee 0 + t.J.mass * t.H + 2*t.tiny := by
  waterfall [h.data, h.1.air h.1.runs, h.1.layer, h.1.cost h.1.runs]
    unfold [Farm.main, Farm.fuel, feed, chi]

omit h in
lemma cold (hm : t.Runs m) :
    t.farm.cold m = t.H * (((t.k:ℝ)-m)/t.k) := by
  unfold Farm.cold Slots.slope
  rw [Nat.cast_sub hm.2]

lemma ignition (hm : t.Runs m) : t.farm.ignition m ≤ t.H := by
  waterfall [h.data, hm, h.1.air hm, cold hm] unfold [Farm.ignition]

lemma recovery (hm : t.Runs m) :
    t.J.mass * (t.H - t.farm.cold m) - t.fee 0 - 4*t.tiny
      ≤ t.farm.recovery m (t.fee 0) := by
  have ca : t.farm.cold m ∈ Set.Icc 0 t.H := by
    waterfall [h.data, hm, cold hm]
  have earn :
      K.d * W.L * (t.H - t.farm.cold m) - t.tiny ≤
        credit t.X W K t.H (t.farm.ignition m) := by
    have gain := chi.le (x := t.H - t.farm.ignition m) (show 0 ≤ W.δ by waterfall [h.data])
    waterfall [h.data, hm, h.1.air hm, ca, gain] unfold [credit, Farm.ignition]
  -- Together with dues (scalar at cold + band supplement),
  -- this recovers at least the supplement to first order.
  waterfall [h.data, hm, ca, earn, h.pad hm (t.fee 0)]
    unfold [Farm.recovery, Farm.dues, bill, chi]

variable [FineWeb W]

lemma frontMarker (hm : t.Runs m) :
    t.farm.Leaf m (t.band m) p.z (t.fee 0) :=
  h.marker hm (by waterfall [h.data]) (by waterfall [h.data])

end Low

/-- Precision reached by slab. -/
abbrev base := t.k + (t.k+1)*p.l

abbrev baseWidth := t.k * p.width
abbrev baseCost := (t.k:ℝ)^2 / W.c * (p.width * t.J.cost) + t.reserve

/-- Accumulated front allowance through i, less initial digit surcharge. -/
abbrev steps (i : ℕ) :=
  i*(2*t.fee 0 + 6*t.tiny) + t.J.mass*t.H*i*(1 - ((i:ℝ)-1)/(2*(t.k:ℝ)))

abbrev idle := bill W K t.H 1
abbrev bulk := (t.k+1:ℝ)*(t.fee p.D + 2*t.tiny)

namespace Low

variable {t} (h : Low t)
include h

lemma length :
    (p.l:ℝ) ∈ Set.Icc (p.D / W.L) (p.D / W.L + 1) :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by waterfall [h.data])).le⟩

variable [FineWeb W]

lemma faces (kit : t.farm.Kit) :
    t.farm.Plan 0 t.k (t.row+t.farm.u) (t.steps t.k + t.idle) := by
  let f (i : ℕ) := if i = 0 then -t.idle else t.steps i
  have rows (i) (hi : i < t.k) :
      t.farm.Plan i (i+1) t.row (f (i+1) - f i) := by
    dsimp only [f]
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    by_cases iz : i = 0
    · rw [ite_eq_left iz]; subst i
      apply (Segment.idle (w := t.row) (Nat.le_succ _)).weaken le_rfl
      rw [bill_zero]
      waterfall [h.data]

    rw [ite_eq_right iz]
    have ri : t.Runs i := ⟨Nat.pos_of_ne_zero iz, hi.le⟩
    have seg := kit.front hi (h.ignition ri) (h.frontMarker h.1.runs) (h.frontMarker ri)
    apply seg.weaken (h.row_le (by waterfall [h.data]))
    waterfall [h.data, ri, cold ri, h.main, h.recovery ri]
  have hk : 1 ≤ t.k := h.1.runs.1
  have count : t.k ≤ Real.exp t.farm.u :=
    (show (t.k:ℝ) ≤ t.X^5000 by waterfall [h.data]).trans h.1.openFarm.count
  have all := Segment.concat_range (pos := id) rows count
  rw [Finset.sum_range_sub] at all
  simpa only [id_eq, f, ite_eq_right (Nat.ne_of_gt hk), ↓reduceIte, sub_neg_eq_add] using all

lemma slab (kit : t.farm.Kit) :
    t.farm.Plan t.k t.base t.row t.bulk := by
  let w := p.l * W.L + p.z + 1
  have width : w ∈ Set.Icc p.z (p.D + 10*p.v) := by waterfall [h.data, h.length]
  have marker := h.marker h.1.runs (by waterfall [h.data]) width
  refine (kit.slab marker h.1.digit (le_refl w)).weaken (h.row_le width.2) ?_
  exact mul_le_mul_of_nonneg_left (h.slab_cost _ (by waterfall [h.data, h.length]))
    (by positivity)

omit [FineWeb W] in
lemma budget :
    t.steps t.k + t.idle + t.bulk ≤ Half t.J t.k t.H + t.baseCost := by
  waterfall [h.data] unfold [bill, chi, Half]

lemma trunk (farm : Farm.API) :
    Train p.S t.J t.k t.H t.base t.baseWidth t.baseCost := by
  have kit := farm _ h.1.openFarm
  have w : t.row ≤ t.row + t.farm.u := by waterfall [h.data]
  exact ((h.faces kit).concat ((h.slab kit).weaken w le_rfl)).weaken
    (by waterfall [h.data]) h.budget

lemma loose (farm : Farm.API) (hT : p.T = 0) : t.Served := by
  have prec : t.prec ≤ t.base := by waterfall [h.data, hT, h.length, h.1.prec]
  exact ((h.trunk farm).back h.1.temp_pos.le (Nat.zero_le _) prec).weaken
    (by waterfall [h.data]) (by waterfall [h.data])

end Low
end Node

lemma loose (farm : Farm.API) : Loose := by
  intro W K _ p hT t v k
  exact Node.Low.loose ⟨v, k⟩ farm hT

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
