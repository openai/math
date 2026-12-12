module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexPeriod
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FacePeriod
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Integration
public import Mathlib.Analysis.Convex.Measure

/-!
# Computing the simplex periods by integration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open AlgebraicGeometry CategoryTheory Simplicial Betti Analytic Geo
open Effective MeasureTheory

attribute [local irreducible]
  DiffSpace.derived
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.toForm

namespace Leaf.Good

variable {n : ℕ} {l : Leaf n} (h : l.Good) (σ : ℚ →+* ℂ)

lemma integral_dx :
    Form.integrate ⟨h.sing (Sp.pt σ), h.smooth _⟩
      (asForm σ (l.p.dx l.row rfl)) = l.simplexIntegral := by
  obtain ⟨F, hf, e⟩ := h.smooth (Sp.pt σ)
  have hx (i : Fin n) (t : BoxSpace n) (ht : t ∈ ordered n) :
      (F t).val.evalΓ (Sp.global (l.p.x i)) = t i := by
    rw [← range_times] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [e]
    exact (Scheme.pt.evalΓ_global ..).trans (h.read_x ..)
  have hy (t : BoxSpace n) (ht : t ∈ ordered n) :
      (F t).val.evalΓ (Sp.global (l.p.y l.row)) = l.val t := by
    rw [← range_times] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [e]
    exact (Scheme.pt.evalΓ_global ..).trans (h.read_y ..)
  rw [Eqns.dx, NForms.integrate_asForm_mk _ F _ _ _ hf e, Eqns.dxWord, NForms.integrand_one]
  rw [simplexIntegral, ← integral_complex_ofReal]
  have hi := interior_ae_eq_of_null_frontier ((convex_ordered n).addHaar_frontier volume)
  rw [← Measure.restrict_congr_set hi]
  refine setIntegral_congr_fun isOpen_interior.measurableSet (fun t ht => ?_)
  have hd (i : Fin n) :
      fderiv ℝ (fun u => (F u).val.evalΓ (Sp.global (l.p.x i))) t =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) :=
    (ContinuousLinearMap.hasFDerivAt _ |>.congr_of_eventuallyEq
      (eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) fun u hu => hx i u hu)).fderiv
  simp only [NForms.integrandWord, hy t (interior_subset ht), hd]
  convert mul_one (l.val t : ℂ) using 2
  convert Matrix.det_one (n := Fin n) (R := ℂ) using 2
  ext i j
  simp [timeVector_apply, Matrix.one_apply, apply_ite]

lemma smoothSect (i : l.p.diagram.Idx) :
    SmoothSimplex ((h.sect (Sp.pt σ)).atSing i) := (h.onFace i.2).smooth _

def integralAt (i : l.p.diagram.Idx) : ℂ :=
  Form.integrate ⟨(h.sect (Sp.pt σ)).atSing i, h.smoothSect σ i⟩
    (asForm σ ((l.p.form l.row).val i i.1))

lemma integralAt_top : h.integralAt σ l.p.top = l.simplexIntegral := by
  unfold integralAt
  erw [l.p.form_top l.row]
  exact ((h.onFace _).integral_dx σ).trans
    (congrArg Complex.ofReal (setIntegral_congr_fun (measurableSet_ordered n) l.val_onFace_top))

lemma integralAt_of_ne (i) (hi : i ≠ l.p.top) : h.integralAt σ i = 0 := by
  rw [integralAt, Eqns.form_of_ne _ _ i hi, map_zero, map_zero]

end Leaf.Good

open FaceData

theorem assemblyStepSimplexPeriod [Geo.Comparison] : SimplexPeriod where
  eq {n} {l} h σ := by
    rw [h.periodFunctional_apply, Eqns.fClass]
    rw [Section.evalH_period_fromForms _ (h.smoothSect σ) l.p.smooth_cell (l.p.form_cycle _)]
    change weight n • (∑ i, weight i.1 • h.integralAt σ i) = _
    erw [Fintype.sum_eq_single l.p.top]
    · rw [h.integralAt_top, ← mul_smul, show l.p.top.1 = n from rfl, weight_mul, one_smul]
    · exact fun i hi => by rw [h.integralAt_of_ne σ i hi, smul_zero]

end OAI.NumberTheory.Transcendence.Rect
