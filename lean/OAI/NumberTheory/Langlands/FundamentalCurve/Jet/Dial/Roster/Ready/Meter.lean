module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Mask
public import OAI.NumberTheory.Langlands.Meter.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.MeterCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reading the dial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open _root_.MeasureTheory

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {E F : Set (TimeGroup G)}

omit [LengthComplete R.G] in
lemma weight_nn : 0 ≤ r.weight := Finset.sum_nonneg fun i _ =>
  mul_nonneg (R.rank_nonneg _) (h.phase i).tape.mult_pos.le

def meter (B : Box L) (w) : Meter (r.S B w).Cut (TimeGroup G) where
  cell := r.mask B w
  measure := ENNReal.ofReal r.weight •
    (TimeGroup.kappa G).withDensity fun z => ENNReal.ofReal (B.profile z)
  cell_empty := h.empty ..
  cell_univ := h.univ ..
  cell_inter := h.inter B w
  cell_union := h.union B w
  cell_not_meas k := by
    simp_rw [mask, Tape.Label.mask, dite_eq_right k, pack_eq, Mix.bot]
  measure_apply {E} e := by
    rw [Sb.rk_bot, sub_zero, h.mask_rank B w e, Measure.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul h.weight_nn, withDensity_apply _ e, Profile.mass_restrict,
      ofReal_integral_eq_lintegral_ofReal B.profile.integrable.restrict
        (Filter.Eventually.of_forall B.profile.nonneg)]

variable {w : ℝ} {U V : (r.S B w).Cut}

lemma reads (x : r.Splits B w U) : r.Reads B w U (r.dial B w U) := by
  have ex : ∃ μ, r.Reads B w U μ := meter_cut (m := h.meter B w) x (Sb.rk_bot _)
  rw [dial, dite_eq_left ex]
  exact ex.choose_spec

lemma mass (x : r.Splits B w U) :
    (r.dial B w U) Set.univ = ENNReal.ofReal (rk U) := by
  rw [h.reads x _ .univ, h.univ, inf_top_eq]

lemma finite_dial (x : r.Splits B w U) : IsFiniteMeasure (r.dial B w U) :=
  ⟨by rw [h.mass x]; exact ENNReal.ofReal_lt_top⟩

lemma dial_le (x : r.Splits B w U) (y : r.Splits B w V) (le : U ≤ V) :
    r.dial B w U ≤ r.dial B w V :=
  Measure.le_iff.mpr fun E e => by
    rw [h.reads x E e, h.reads y E e]
    exact ENNReal.ofReal_le_ofReal (rk_mono (inf_le_inf le le_rfl))

lemma dial_top (B w) : r.dial B w ⊤ = (h.meter B w).measure :=
  Measure.ext fun _ e => by
    rw [h.reads (h.splits_top B w) _ e, Meter.measure_apply _ e,
      top_inf_eq, Sb.rk_bot, sub_zero]
    rfl

lemma top_M (B w) : r.M B w ⊤ = r.weight * B.moment := by
  rw [M, h.dial_top]
  simp only [meter, integral_smul_measure, ENNReal.toReal_ofReal h.weight_nn, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul B.profile.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← B.moment_profile (G := G)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (B.profile.nonneg_apply _),
    mul_comm _ (TimeGroup.scale _)]
  rfl

lemma bot_M (B w) : r.M B w ⊥ = 0 := by
  have x : r.Splits B w ⊥ := fun _ _ => by simp
  have eq : r.dial B w ⊥ = 0 := by rw [← Measure.measure_univ_eq_zero, h.mass x]; simp
  rw [M, eq, integral_zero_measure]

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
