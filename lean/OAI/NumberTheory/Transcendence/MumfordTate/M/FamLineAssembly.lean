module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamFortifySpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBig
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkRescaleSpec
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineConstruction
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamRescale
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCuspBaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSlice

/-!
# Measuring line existence and fortification

* Finish construction of a measuring line with given ordinary-locus.
* Rescale to reach the stronger, fortified marking hypothesis, with no
  change to path capture or ambient geometry.
-/

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

public theorem assemblyStepLine : LineGeometry.Existence :=
  ⟨LineGeometry.exists_for_of_rdim ProjectiveLine.rdim_π⟩

namespace TameFamily.Curve

variable {F : Farm} {G : TameFamily F}

open MeasuringChart

noncomputable def rescaled (B : G.Curve) (a : ℚˣ) : G.Curve where
  m := B.m
  C := B.C.rescale a
  beacon := B.beacon.baseChange (B.C.cartAffine a) (rescaleHom_dvd a)
  witness := B.witness.baseChange (B.C.cartAffine a) (rescaleHom_dvd a)
    (dvd_mul_left _ (Polynomial.C (a.val)⁻¹))
  slice := B.slice.baseChange ((B.C.cartOrdinary a).app Cube.empty)
  cube := B.cube.baseChange (B.C.cartOrdinary a)

lemma captures_rescaled (B : G.Curve) (a : ℚˣ)
    {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x)
    (h : Captures B.slice.g γ) :
    Captures (B.rescaled a).slice.g γ := by
  let e := B.C.ordIso a
  refine h.of_factor _ ⟨e.inv.pt, e.inv.continuous_pt⟩ fun t => ?_
  change B.slice.g (e.hom.pt (e.inv.pt t)) = _
  rw [← Scheme.pt.pt_comp, Iso.inv_hom_id, Scheme.pt.pt_id]

lemma big_rescaled (B : G.Curve) (hb : B.Big) (a : ℚˣ) : (B.rescaled a).Big := by
  obtain ⟨z, hz, hd⟩ := hb
  have ha : algebraMap ℚ ℂ a.val ≠ 0 := (_root_.map_ne_zero _).mpr a.ne_zero
  refine ⟨z / algebraMap ℚ ℂ a.val, div_ne_zero hz ha, ?_⟩
  change aeval _ (Polynomial.C (a.val)⁻¹ * B.C.d.comp (Polynomial.C a.val * X)) = 0
  rw [map_mul, aeval_comp, map_mul, aeval_C, aeval_C, aeval_X,
    mul_div_cancel₀ _ ha, hd, mul_zero]

lemma exists_rescaled [Beacon.RescaleTheorem] (B : G.Curve) (p : Nat.Primes) :
    ∃ a, (B.rescaled a).Fortified p := by
  obtain ⟨x, hx, hd, hm⟩ := Beacon.RescaleTheorem.rescale p B.C.d B.C.aff.coeff_zero
    B.C.aff.coeff_one B.beacon (B.C.projective_chart _) (B.witness.p ≫ B.witness.x)
    (fun i => {y | y ∉ PSpace.chart i}) (fun i => (PSpace.chart i).2.isClosed_compl)
    (fun y => by
      obtain ⟨i, hi⟩ := PSpace.exists_mem_chart y
      exact ⟨i, fun hn => hn hi⟩)
    B.witness.faces
  let a := Units.mk0 x hx
  exact ⟨a, hd, hm _ (rescaleHom_X a) (B.C.cartAffine a) (rescaleHom_dvd a)⟩

public theorem assemblyStepFortification [Beacon.RescaleTheorem] : Fortification where
  fortify B p _ _ γ h := by
    obtain ⟨a, ha⟩ := B.exists_rescaled p
    exact ⟨B.rescaled a, ha, B.captures_rescaled a γ h⟩

public theorem assemblyStepBig [Beacon.RescaleTheorem] : FortificationBig where
  fortify B hb p _ _ γ h := by
    obtain ⟨a, ha⟩ := B.exists_rescaled p
    exact ⟨B.rescaled a, B.big_rescaled hb a, ha, B.captures_rescaled a γ h⟩

end TameFamily.Curve
end OAI.NumberTheory.Transcendence.MumfordTate.M
