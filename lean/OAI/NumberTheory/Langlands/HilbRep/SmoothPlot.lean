module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
import OAI.NumberTheory.Langlands.SmoothOrder
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.LieTheory.Langlands.Prod
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families and orbit derivatives

A family of smooth vectors whose orbit map depends jointly smoothly
on the group element and parameter still depends smoothly after
applying any continuous linear map into a Banach space.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory LieTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Local notion of a smooth family of smooth vectors, via joint
smoothness of the orbit map near the identity. -/
def SPlotAt (v : U → π.Smooth) (x : U) : Prop :=
  ContDiffAt ℝ ∞ (fun z : LieAlg G × U => π.ρ (exp z.1) (v z.2)) (0, x)

namespace SPlotAt

variable {π} {v : U → π.Smooth} {x : U}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma orbit {p : V → G} {f : V → U} {y : V}
    (hv : π.SPlotAt v (f y)) (hp : PlotAt ∞ p y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => π.ρ (p z) (v (f z))) y := by
  obtain ⟨u, hu, hc, he⟩ := hp.exists_rep
  have h : ContDiffAt ℝ ∞ (fun z => π.ρ (exp (u z)) (v (f z))) y :=
    ContDiffAt.comp (g := fun z : LieAlg G × U => π.ρ (exp z.1) (v z.2)) y
      (by simpa only [hu, SPlotAt] using hv) (hc.prodMk hf)
  refine ((((π.ρ (p y)).restrictScalars ℝ).contDiff.contDiffAt).comp y h).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  rw [hz, π.ρ_mul]
  rfl

lemma comp {f : V → U} {y : V} (hv : π.SPlotAt v (f y)) (hf : ContDiffAt ℝ ∞ f y) :
    π.SPlotAt (fun z => v (f z)) y :=
  orbit (f := fun z : LieAlg G × V => f z.2) hv (plotAt_exp.comp contDiffAt_fst)
    (hf.comp _ contDiffAt_snd)

lemma const (a : π.Smooth) : π.SPlotAt (fun _ => a) x :=
  a.property.comp_plotAt (plotAt_exp.comp contDiffAt_fst)

lemma val (hv : π.SPlotAt v x) : ContDiffAt ℝ ∞ (fun y => (v y : π)) x := by
  simpa only [id_eq, π.ρ_one] using orbit (f := id) hv (plotAt_const 1) contDiffAt_id

lemma sρ (hv : π.SPlotAt v x) {p : U → G} (hp : PlotAt ∞ p x) :
    π.SPlotAt (fun y => π.sρ (p y) (v y)) x := by
  unfold SPlotAt
  simp only [val_sρ, ← π.ρ_mul]
  exact orbit hv ((plotAt_exp.comp contDiffAt_fst).mul (hp.comp contDiffAt_snd))
    contDiffAt_snd

lemma dρ (hv : π.SPlotAt v x) (X : LieAlg G) :
    π.SPlotAt (fun y => π.dρ X (v y)) x := by
  let f (z : LieAlg G × U) (Y : LieAlg G) :=
    π.ρ (exp z.1 * exp Y) (v z.2)
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) ((0, x), 0) :=
    orbit hv ((plotAt_exp.comp (contDiffAt_fst.comp _ contDiffAt_fst)).mul
      (plotAt_exp.comp contDiffAt_snd)) (contDiffAt_snd.comp _ contDiffAt_fst)
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (f z) 0) (0, x) :=
    ContDiffAt.fderiv h contDiffAt_const (by simp)
  refine (hd.clm_apply (contDiffAt_const (c := X))).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  exact congrFun (π.orbit_dρ X (v z.2)) (exp z.1)

lemma dρs (hv : π.SPlotAt v x) (xs : List (LieAlg G)) :
    π.SPlotAt (fun y => π.dρs xs (v y)) x := by
  induction xs with
  | nil => exact hv
  | cons X xs ih => exact ih.dρ X

lemma continuousAt (hv : π.SPlotAt v x) : ContinuousAt v x :=
  (π.smooth_tendsto_iff).mpr (fun xs => (hv.dρs xs).val.continuousAt)

end SPlotAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma SPlotAt.map {π : HilbRep G} {v : U → π.Smooth} {x : U} (hv : π.SPlotAt v x)
    (T : π.Smooth →L[ℂ] E) :
    ContDiffAt ℝ ∞ (fun y => T (v y)) x := by
  obtain ⟨s, L, h⟩ := π.exists_eq_sum_dρs T
  simp_rw [h]
  exact ContDiffAt.sum (fun xs _ =>
    ((L xs).restrictScalars ℝ).contDiff.contDiffAt.comp _ (hv.dρs xs).val)

lemma orbit_clm_smooth (T : π.Smooth →L[ℂ] E) (v : π.Smooth) :
    Langlands.Smooth (fun g => T (π.sρ g v)) :=
  isC_iff_isCAt.mpr (fun g => ((SPlotAt.const v).sρ (plotAt_coord g 0)).map T)

omit [CompleteSpace E] in
lemma hasDerivAt_orbit_clm (T : π.Smooth →L[ℂ] E) (v : π.Smooth) (X : LieAlg G) :
    HasDerivAt (fun t : ℝ => T (π.sρ (exp (t • X)) v)) (T (π.dρ X v)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := (T.continuous.tendsto _).comp (π.tendsto_dρ X v)
  simpa only [Function.comp_def, ContinuousLinearMap.map_smul_of_tower, map_sub,
    zero_add, zero_smul, exp_zero, map_one, one_apply_eq_self] using h

lemma leftDeriv_orbit_clm (T : π.Smooth →L[ℂ] E) (v : π.Smooth) (X : LieAlg G) :
    leftDeriv X (fun g => T (π.sρ g v)) = fun g => T (π.sρ g (π.dρ X v)) := by
  funext g
  apply (((π.orbit_clm_smooth T v).isCAt g).hasDerivAt (by simp) X).unique
  simp only [map_mul]
  exact π.hasDerivAt_orbit_clm (T.comp (π.sρ g)) v X

lemma leftItr_orbit_clm (T : π.Smooth →L[ℂ] E) (v : π.Smooth) (xs : List (LieAlg G)) :
    leftItr xs (fun g => T (π.sρ g v)) = fun g => T (π.sρ g (π.dρs xs v)) := by
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    change leftDeriv X (leftItr xs _) = _
    rw [ih, π.leftDeriv_orbit_clm]
    rfl

lemma rightDeriv_orbit_clm (T : π.Smooth →L[ℂ] E) (v : π.Smooth) (X : LieAlg G) :
    rightDeriv X (fun g => T (π.sρ g v)) = fun g => T (π.dρ X (π.sρ g v)) := by
  funext g
  have h := congrFun (π.leftDeriv_orbit_clm T (π.sρ g v) X) 1
  unfold leftDeriv leftD at h
  simp only [one_mul, map_one] at h
  unfold rightDeriv rightD
  simp only [map_mul]
  exact h

lemma rightItr_orbit_clm (T : π.Smooth →L[ℂ] E) (v : π.Smooth) (xs : List (LieAlg G)) :
    rightItr xs (fun g => T (π.sρ g v)) = fun g => T (π.dρs xs.reverse (π.sρ g v)) := by
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    change rightDeriv X (rightItr xs _) = _
    rw [ih]
    simp only [List.reverse_cons, π.dρs_append]
    exact π.rightDeriv_orbit_clm (T.comp (π.dρs xs.reverse)) v X

variable {H : Type*} [Group H] [TopologicalSpace H] [IsMatrixLie H]

lemma isCAt_clm_of_orbit {v : H → π.Smooth} {h : H}
    (hv : IsCAt ∞ (fun z : G × H => π.ρ z.1 (v z.2)) (1, h))
    (T : π.Smooth →L[ℂ] E) :
    IsCAt ∞ (fun y => T (v y)) h := by
  apply SPlotAt.map (x := 0) (v := fun X => v (h * exp X)) _ T
  let p (z : LieAlg G × LieAlg H) := (exp z.1, h * exp z.2)
  have hp : PlotAt ∞ p (0, 0) :=
    (plotAt_exp.comp contDiffAt_fst).prodMk ((plotAt_coord h _).comp contDiffAt_snd)
  have e : p (0, 0) = (1, h) := by simp [p, exp_zero]
  rw [← e] at hv
  exact hv.comp_plotAt hp

lemma smooth_clm_of_orbit {v : H → π.Smooth}
    (hv : Langlands.Smooth (fun z : G × H => π.ρ z.1 (v z.2)))
    (T : π.Smooth →L[ℂ] E) :
    Langlands.Smooth (fun y => T (v y)) :=
  isC_iff_isCAt.mpr (fun _ => π.isCAt_clm_of_orbit (hv.isCAt _) T)

end OAI.NumberTheory.Langlands.HilbRep
