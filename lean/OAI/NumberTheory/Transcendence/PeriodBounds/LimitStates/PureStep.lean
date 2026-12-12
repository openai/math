module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Saturation

/-!
# Purity transfer (no locality required)

Substantial adaptations of IteratedPeriods.SaturatedRegisterBand.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}
variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

local notation "c" => anchor B X
local notation "A" => algebraMap ℝ (Ht B.U)

variable {l u : ℝ} {x y : Obj B X}

lemma PureOn.ordered (hx : PureOn l u x) : l ≤ u := hx.band.ordered
lemma PureOn.lower (hx : PureOn l u x) : c l ≤ x := hx.band.lower
lemma PureOn.upper (hx : PureOn l u x) : x ≤ c u := hx.band.upper

lemma PureOn.bracket_anchors (l u : ℝ) (x y : Obj B X) :
    bracket x y (c l) (c u) = A (u - l) * (y.length - x.length) := by
  simpa only [shift_anchor, add_sub_cancel] using bracket_shift x y (c l) (u - l)

lemma PureOn.orth (hx : PureOn l u x) : bracket (c l) x x (c u) = 0 := by
  have h := bracket_add (c l) x (c l) (c u) x
  rwa [bracket_anchors, bracket_self, hx.cold, add_eq_left] at h

lemma PureOn.hot (hx : PureOn l u x) :
    sq x (c u) = A (u - l) * ((c u).length - x.length) := by
  have h := bracket_add x (c u) (c l) (c u) x
  rwa [bracket_anchors, bracket_self, bracket_comm, hx.orth, zero_add] at h

lemma PureOn.sq_le (hx : Band l u x) (hy : Band l u y) (h : x ≤ y) :
    sq x y ≤ A (u - l) * (y.length - x.length) := by
  simpa only [le_def.mp h, zero_add, D_of_le h] using hx.sq_le hy

lemma PureOn.of_cold (hx : Band l u x)
    (ge : A (u - l) * (x.length - (c l).length) ≤ sq (c l) x) : PureOn l u x :=
  (pureOn_iff_cold hx).mpr (le_antisymm (sq_le (band_anchor B X le_rfl hx.ordered) hx hx.lower) ge)

lemma PureOn.of_hot (hx : Band l u x)
    (ge : A (u - l) * ((c u).length - x.length) ≤ sq x (c u)) : PureOn l u x := by
  have h := bracket_add x (c u) (c l) (c u) x
  have k := bracket_add (c l) x (c l) (c u) x
  rw [bracket_anchors, bracket_self, bracket_comm] at h
  rw [bracket_anchors, bracket_self] at k
  exact of_cold hx (by linear_combination ge - k + h)

lemma pureOn_cold (h : l ≤ u) : PureOn l u (c l) :=
  (pureOn_iff_cold (band_anchor B X le_rfl h)).mpr (by rw [sq_self, sub_self, mul_zero])

lemma pureOn_hot (h : l ≤ u) : PureOn l u (c u) :=
  PureOn.of_hot (band_anchor B X h le_rfl) (by rw [sq_self, sub_self, mul_zero])

/-- Comparable pure endpoints saturate. -/
lemma PureOn.sq_eq (hx : PureOn l u x) (hy : PureOn l u y) (h : x ≤ y) :
    sq x y = A (u - l) * (y.length - x.length) := by
  -- The first two increments are orthogonal, by Monge.
  have k := le_antisymm ((bracket_mono hx.lower hy.upper x).trans_eq hx.orth)
    (bracket_nonneg hx.lower h)
  have e := bracket_square (c l) x y
  rw [k, mul_zero, add_zero, hx.cold, hy.cold] at e
  linear_combination -e

/-- Transfer along a saturated upper edge. -/
lemma PureOn.rise (hx : PureOn l u x) (hy : Band l u y) (h : x ≤ y)
    (ge : A (u - l) * (y.length - x.length) ≤ sq x y) : PureOn l u y := by
  have q := sq_via hx.lower h
  rw [hx.cold] at q
  exact of_cold hy (by linear_combination q + ge)

/-- Transfer along a saturated lower edge. -/
lemma PureOn.fall (hy : PureOn l u y) (hx : Band l u x) (h : x ≤ y)
    (ge : A (u - l) * (y.length - x.length) ≤ sq x y) : PureOn l u x := by
  have q := sq_via h hy.upper
  rw [hy.hot] at q
  exact of_hot hx (by linear_combination q + ge)

/-- Pure by comparison with the outputs. -/
lemma PureOn.of_diamond (ha : PureOn l u (x ⊓ y)) (hb : PureOn l u (x ⊔ y)) :
    PureOn l u x := by
  have hx : Band l u x :=
    ⟨ha.ordered, ha.lower.trans inf_le_left, le_sup_left.trans hb.upper⟩
  have hy : Band l u y :=
    ⟨ha.ordered, ha.lower.trans inf_le_right, le_sup_right.trans hb.upper⟩
  have k := sq_le (band_anchor B X le_rfl ha.ordered) hy hy.lower
  have q := sq_compare (c l) x (c l) y
  rw [inf_idem, sup_idem, ha.cold, hb.cold] at q
  exact of_cold hx (by linear_combination k + q - A (u-l) * valuation x y)

/-- Bottom corner. -/
lemma PureOn.inf (hx : PureOn l u x) (hy : PureOn l u y)
    (h : PureOn l u (x ⊔ y)) : PureOn l u (x ⊓ y) := by
  apply hx.fall (hx.band.inf hy.band) inf_le_left
  rw [← sq_opposite, hy.sq_eq h le_sup_right]
  exact le_of_eq (by linear_combination -A (u-l) * valuation x y)

/-- Top corner. -/
lemma PureOn.sup (hx : PureOn l u x) (hy : PureOn l u y)
    (h : PureOn l u (x ⊓ y)) : PureOn l u (x ⊔ y) := by
  apply hy.rise (hx.band.sup hy.band) le_sup_right
  rw [sq_opposite, h.sq_eq hx inf_le_left]
  exact le_of_eq (by linear_combination A (u-l) * valuation x y)

lemma PureOn.geo_cold (hx : PureOn l u x) (t : I) :
    geo (c l) x t = x ⊓ c (l + t * (u-l)) := by
  simpa only [shift_anchor] using
    geo_saturated (sub_nonneg.mpr hx.ordered) hx.lower
      (by rw [shift_anchor, add_sub_cancel]; exact hx.upper) hx.cold t

lemma PureOn.geo_hot_shift (hx : PureOn l u x) (t : I) :
    geo x (c u) t = c u ⊓ shift x (t * (u-l)) :=
  geo_saturated (sub_nonneg.mpr hx.ordered) hx.upper
    (by simpa using shift_mono_left hx.lower (u-l)) hx.hot t

lemma PureOn.geo_hot (hx : PureOn l u x) (t : I) :
    geo x (c u) t = x ⊔ c (l + t * (u-l)) := by
  have hm : geo (c l) (c u) t = c (l + t * (u-l)) := by
    rw [geo_anchor]
    congr 1
    ring
  symm
  refine eq_of_length_le
    (sup_le (le_geo le_rfl hx.upper t) (hm ▸ geo_mono hx.lower le_rfl t)) ?_
  apply le_of_eq
  apply (add_left_cancel_iff (a := (x ⊓ c (l + t * (u-l))).length)).mp
  rw [valuation, ← hx.geo_cold, ← hm, length_geo, length_geo, length_geo]
  ring

lemma PureOn.warm (hx : PureOn l u x) (t : I) :
    PureOn (l + t * (u-l)) u (geo x (c u) t) := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr hx.ordered) t.2.2
  have le : l + t * (u-l) ≤ u := by linarith
  refine of_hot ⟨le, ?_, geo_le hx.upper le_rfl t⟩ (le_of_eq ?_)
  · rw [hx.geo_hot]
    exact le_sup_right
  · rw [length_geo, sq_geo_right, hx.hot]
    simp only [map_sub, map_add, map_mul]
    ring

/-- Error in order from squared radial excess: compare a chord to an
arbitrary object in the narrowed band. Sorting above x then cutting
makes the squared-excess bound see even the order defect. -/
lemma PureOn.excess_hot (hx : PureOn l u x) (t : I)
    (hy : Band (l + t * (u-l)) u y) :
    sq x (geo x (c u) t) + 2 * A (t * (u-l)) * D y (geo x (c u) t) ≤ sq x y := by
  have wz : geo x (c u) t ≤ y ⊔ x := by
    rw [hx.geo_hot]; exact sup_le le_sup_right (hy.lower.trans le_sup_left)
  have cut : (y ⊔ x) ⊓ shift x (t * (u-l)) = geo x (c u) t := by
    rw [hx.geo_hot_shift] at wz ⊢
    exact le_antisymm (inf_le_inf_right _ (sup_le hy.upper hx.upper)) (le_inf wz inf_le_right)
  apply le_trans _ (show sq x (y ⊔ x) ≤ sq x y by
    rw [sup_comm, sq_via_sup x y]
    exact le_add_of_nonneg_right (sq_ge_zero ..))
  rw [sq_cut x (y ⊔ x) (t * (u-l)), cut,
    D_sup_left_of_le (le_geo le_rfl hx.upper t)]
  gcongr
  exact le_add_of_nonneg_right (sq_ge_zero ..)

lemma PureOn.le_geo_of_sq (hx : PureOn l u x) {t : I} (ht : 0 < t)
    (hy : Band (l + t * (u-l)) u y)
    (e : sq x y ≤ sq x (geo x (c u) t)) :
    y ≤ geo x (c u) t := by
  rcases hx.ordered.eq_or_lt with rfl | lt
  · exact le_geo (hy.upper.trans hx.lower) hy.upper _
  have g := (hx.excess_hot t hy).trans e
  have p : 0 < A (t * (u-l)) := by
    simpa using algebraMap_strictMono (Ht B.U)
      (mul_pos (show 0 < (t:ℝ) from ht) (sub_pos.mpr lt))
  by_contra h
  rw [le_def] at h
  exact g.not_gt (lt_add_of_pos_right _
    (mul_pos (by positivity) (lt_of_le_of_ne' (D_nonneg ..) h)))

lemma PureOn.shift (hx : PureOn l u x) (s : ℝ) :
    PureOn (l+s) (u+s) (Obj.shift x s) := by
  refine (pureOn_iff_cold (hx.band.shift s)).mpr ?_
  rw [← shift_anchor, sq_shift_shift, length_shift, length_shift, hx.cold,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

variable {Y Z : ι → Type}
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

lemma PureOn.pack (hx : PureOn l u x) {b : Obj B Y} (hy : PureOn l u b) :
    PureOn l u (pack x b) := by
  refine (pureOn_iff_cold (hx.band.pack hy.band)).mpr ?_
  rw [← pack_anchor, sq_pack, length_pack, length_pack, hx.cold, hy.cold]
  ring

lemma PureOn.relabel (hx : PureOn l u x) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    PureOn l u (relabel e x) := by
  refine (pureOn_iff_cold (hx.band.relabel he)).mpr ?_
  rw [← relabel_anchor he, sq_relabel he, length_relabel he, length_relabel he, hx.cold]

lemma pureOn_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    PureOn l u (relabel e x) ↔ PureOn l u x :=
  ⟨fun h => (relabel_symm_cancel he x) ▸ h.relabel he.symm, fun h => h.relabel he⟩

lemma PureOn.of_grade {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e)
    (hx : Band l u x) (hq : PureOn l u (gradeQ e x)) (hk : PureOn l u (gradeK e x)) :
    PureOn l u x := by
  refine of_cold hx (le_trans (le_of_eq ?_) (sq_grade he _ _))
  rw [← length_grade he, ← length_grade he (c l), gradeQ_anchor B he, gradeK_anchor B he,
    hq.cold, hk.cold]
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj
