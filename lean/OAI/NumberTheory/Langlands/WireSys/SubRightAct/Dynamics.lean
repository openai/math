module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TangentLaw
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugePeel
import OAI.NumberTheory.Langlands.GaugeAverage
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-!
# Calibrated horizontal dynamics

`Calibrated D v`: gauge principle under translation at a single place;
yields the tangent law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve MeasureTheory

variable {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct (TimeGroup G))

/-- Abbreviation for the realization. -/
abbrev realization := (D.sub.horiz false).realize.toMap

/-- Evaluation tangent in horizontal spectrum. -/
def tan {v : R.Place} (e : v.Eval) : D.Spec := e.point.restrict D.realization

/-- Calibration for the horizontal realization and its translates, at v. -/
structure Calibrated (v : R.Place) : Prop extends D.Separated where
  calibration (z : TimeGroup G) :
    ∃ j, CommonCalibration D.realization.toTMap j v z.scale ∧
      ∀ X, Nonempty (IsoA (j.c X) (D.realization.c ((D.translate false z).c X)))

omit [TopologicalSpace G] in
theorem tan_isTangent [EvalPointKit R] (v : R.Place) :
    IsTangent D.realization.toTMap (D.tan (v := v)) := isTangent_restrict _ _

namespace Calibrated

open Langlands

variable {D} {v : R.Place} (h : D.Calibrated v)
include h

theorem tight {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ g : Gauge (D.sub.horiz false).R, g.Tight D.realization.toTMap v s t := by
  obtain ⟨_, hc, -⟩ := h.calibration 1
  exact (hc.tight hs hst).imp fun _ => And.left

theorem common : CommonCalibration D.realization.toTMap D.realization.toTMap v 1 where
  pos := zero_lt_one
  rank := D.realization.rank_eq
  rank' := D.realization.rank_eq
  deg _ := by rw [one_mul]
  tight _ _ hs hst := by simpa using h.tight hs hst

variable [EvalPointKit R] [SlopeTensor R]

theorem not_generic (e : v.Eval) : ¬ (D.tan e).IsGeneric := by
  obtain ⟨g, hg⟩ := h.tight zero_lt_one one_lt_two
  exact (D.tan_isTangent v).not_isGeneric (hg.between e) zero_lt_one D.realization.rank_eq

/-- Lift from evaluations to nongeneric points. -/
def pt (e : v.Eval) : D.Pt := ⟨D.tan e, h.not_generic e⟩

theorem trace_eq {a b : v.Eval} (he : D.tan a = D.tan b) (X) (t : ℝ) :
    a.trace (D.realization.c X) t = b.trace (D.realization.c X) t := by
  simpa only [one_mul] using
    h.common.trace (D.tan_isTangent v) (D.tan_isTangent v) he.symm X t

private theorem tan_translate (z : TimeGroup G) {j : TMap (D.sub.horiz false).R R}
    (hj : ∀ X, Nonempty (IsoA (j.c X) (D.realization.c ((D.translate false z).c X)))) :
    IsTangent j (fun e : v.Eval => D.actPoint z (D.tan e)) := by
  intro e X
  rw [h.acts, e.slope_iso (hj X).some]
  exact isTangent_restrict D.realization v e _

theorem trace_smul {a b : v.Eval} {z : TimeGroup G} (he : D.actPoint z (D.tan a) = D.tan b)
    (X) (t : ℝ) :
    a.trace (D.realization.c ((D.translate false z).c X)) (z.scale*t) =
      z.scale * b.trace (D.realization.c X) t := by
  obtain ⟨_, hc, hj⟩ := h.calibration z
  rw [← a.trace_iso (hj X).some]
  exact hc.trace (D.tan_isTangent v) (h.tan_translate z hj) he.symm X t

variable [HavePointCore]

theorem continuous_tan : Continuous (D.tan (v := v)) :=
  (D.tan_isTangent v).continuous fun e => h.maximal (h.pt e)

theorem continuous_pt : Continuous h.pt :=
  Pt.embedding.isInducing.continuous_iff.mpr h.continuous_tan

variable [TotalOnKit R]

theorem map_tan [MeasurableSpace D.Spec] [BorelSpace D.Spec] (z : TimeGroup G) :
    v.law.map (fun e => D.actPoint z (D.tan e)) = v.law.map D.tan := by
  obtain ⟨_, hc, hj⟩ := h.calibration z
  exact (hc.map_eq (D.tan_isTangent v) (h.tan_translate z hj)
    h.continuous_tan (continuous_const.actPoint D h.continuous_tan)).symm

theorem smul_pt (z : TimeGroup G) (e : v.Eval) : z • h.pt e ∈ Set.range h.pt := by
  obtain ⟨_, hc, hj⟩ := h.calibration z
  obtain ⟨e', he⟩ := hc.symm.range_subset (h.tan_translate z hj) (D.tan_isTangent v)
    (continuous_const.actPoint D h.continuous_tan) h.continuous_tan (Set.mem_range_self e)
  exact ⟨_, Pt.injective he⟩

theorem compact_orbit (e : v.Eval) : IsCompact (MulAction.orbit (TimeGroup G) (h.pt e)) := by
  refine (isCompact_range h.continuous_pt).of_isClosed_subset ?_ ?_
  · rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ⟨_, ?_, (h.orbit x).isOpen_range, 1, one_smul _ _⟩
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hx ⟨z⁻¹ * w, by dsimp at hw ⊢; rw [mul_smul, hw, inv_smul_smul]⟩
  · rintro _ ⟨z, rfl⟩
    exact h.smul_pt ..

omit [HavePointCore] in
theorem apart {w : R.Place} (hc : w.Coprime v) (a : v.Eval) (b : w.Eval) :
    D.tan a ≠ D.tan b := by
  intro he
  obtain ⟨g, hg⟩ := h.tight zero_lt_one one_lt_two
  have hz := (b.done_iff ..).mp (hg.other D.realization.rank_eq hc b)
  rw [← D.tan_isTangent w, ← he, D.tan_isTangent v,
    (hg.between a).slope_quot D.realization.rank_eq le_rfl zero_lt_one] at hz
  exact g.pos.ne' hz

end Calibrated
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
