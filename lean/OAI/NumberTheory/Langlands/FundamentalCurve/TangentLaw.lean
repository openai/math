module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointContinuity
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Calibration
import OAI.NumberTheory.Langlands.GaugeAverage
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Point law by calibration

When comparing two calibrated realizations in the same ambient place,
the evaluation maps into the point space have the same range and pushforward
measure. Helper for P2 fc:O12:law.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve MeasureTheory
open scoped Ac

namespace FundamentalCurve.Point

variable {R : Arith}

private def intCLM {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℝ) →L[ℝ] ℝ :=
  have i (f : C(X, ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (i f) (i g)
      map_smul' := fun r f => integral_smul r f }
  l.mkContinuous (μ.real Set.univ) fun f =>
    (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm ..)

theorem measure_ext [CompactSpace (Point R)] [MeasurableSpace (Point R)]
    [BorelSpace (Point R)] {μ ν : Measure (Point R)} [μ.Regular] [ν.Regular]
    (hm : ∀ X, (∫ x, x X ∂μ) = ∫ x, x X ∂ν) :
    μ = ν := by
  let f (X) : C(Point R, ℝ) := ⟨_, continuous_apply X⟩
  let S : Submonoid C(Point R, ℝ) :=
    { carrier := Set.range f
      one_mem' := ⟨_, ContinuousMap.ext fun x => x.unit⟩
      mul_mem' := by
        rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
        exact ⟨_, ContinuousMap.ext fun x => x.tensor X Y⟩ }
  have hd : Dense (Submodule.span ℝ (S : Set C(Point R, ℝ)) : Set C(Point R, ℝ)) := by
    let A := Algebra.adjoin ℝ (S : Set C(Point R, ℝ))
    have hs : A.SeparatesPoints := by
      intro x y hn
      obtain ⟨X,hX⟩ : ∃ X, x X ≠ y X := not_forall.mp (fun h => hn (Point.ext h))
      exact ⟨_, ⟨f X, Algebra.subset_adjoin (Set.mem_range_self X), rfl⟩, hX⟩
    have ha : A.toSubmodule = Submodule.span ℝ (S : Set C(Point R, ℝ)) := by
      rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    rw [← ha]
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs
  have he : intCLM μ = intCLM ν := ContinuousLinearMap.ext_on hd (by
    rintro _ ⟨X,rfl⟩
    exact hm X)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun g =>
    DFunLike.congr_fun he g.toContinuousMap

end FundamentalCurve.Point

namespace FundamentalCurve

variable {R S : Arith} {i j : TMap R S} {v : S.Place} {c : ℝ}

/-- The map sends an evaluation to its point of initial slopes. -/
@[expose] def IsTangent (i : TMap R S) {v : S.Place} (f : v.Eval → Point R) : Prop :=
  ∀ e X, f e X = e.slope (i.c X) 0

theorem isTangent_restrict [EvalPointKit S] (i : Map R S) (v : S.Place) :
    IsTangent i.toTMap (fun e : v.Eval => e.point.restrict i) :=
  fun e X => e.point_apply (i.c X)

variable {f g : v.Eval → Point R}

theorem IsTangent.continuous [SlopeKit S] [CompactSpace (Point R)] (h : IsTangent i f)
    (hmax : ∀ e y, f e ≤ y → f e = y) : Continuous f :=
  continuous_iff_continuousAt.mpr fun e => Point.continuousAt_of_maximal (fun X => by
    simp_rw [h _ X]; exact Place.Eval.lowerSemicontinuous_slope v _ _ e) (hmax e)

variable [SlopeTensor S]

theorem IsTangent.not_isGeneric {d : Gauge R} {s t : ℝ}
    (h : IsTangent i f) {e : v.Eval} (hd : d.Between i e s t) (hs : 0 < s)
    (hi : ∀ A, S.rank (i.g A) = R.rank A) :
    ¬(f e).IsGeneric := by
  intro hg
  have hz := (hg d.U.quot).trans (IsTorsion.rk_eq _)
  rw [h e, hd.slope_quot hi le_rfl hs] at hz
  exact d.pos.ne' hz

namespace CommonCalibration

variable (h : CommonCalibration i j v c) (hf : IsTangent i f) (hg : IsTangent j g)
include h hf hg

theorem trace {a b : v.Eval} (he : f a = g b) (X : R.C) (s : ℝ) :
    b.trace (j.c X) (c * s) = c * a.trace (i.c X) s := by
  refine Gauge.trace_scale h.rank h.rank' ?_ h.pos ?_ X s
  · intro Y
    rw [← hg b Y, ← hf a Y, he]
  · intro s t hs hst
    obtain ⟨d, hi, hj⟩ := h.tight hs hst
    exact ⟨d, hi.between a, hj.between b⟩

variable [TotalOnKit S] [CompactSpace (Point R)] (cf : Continuous f) (cg : Continuous g)
include cf cg

theorem map_eq [MeasurableSpace (Point R)] [BorelSpace (Point R)] :
    v.law.map f = v.law.map g := by
  have : (v.law.map f).InnerRegular := .map_of_continuous cf
  have : (v.law.map g).InnerRegular := .map_of_continuous cg
  apply Point.measure_ext
  intro X
  rw [integral_map cf.aemeasurable (Point.continuous_apply X).aestronglyMeasurable,
    integral_map cg.aemeasurable (Point.continuous_apply X).aestronglyMeasurable]
  simp_rw [hf _ X, hg _ X]
  exact h.integral_slope X

theorem range_subset : Set.range f ⊆ Set.range g := by
  borelize (Point R)
  rintro _ ⟨a,rfl⟩
  by_contra ha
  have hU := (isCompact_range cg).isClosed.isOpen_compl
  have hp := (hU.preimage cf).measure_pos v.law ⟨a,ha⟩
  rw [← Measure.map_apply cf.measurable hU.measurableSet,
    h.map_eq hf hg cf cg, Measure.map_apply cg.measurable hU.measurableSet] at hp
  simp at hp

end CommonCalibration
end FundamentalCurve
end OAI.NumberTheory.Langlands
