module
public import OAI.Yamabe.Monopole.OrbitWeights
public import OAI.Yamabe.Monopole.MomentMapSharpBound
public import OAI.Yamabe.Monopole.OrbitSets
public import OAI.Yamabe.Monopole.TorusMatterTensor

namespace OAI

/-!
Phase and rotation operations in the weight coordinates are realized by the group action.
-/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open Yamabe.MomentMap (CoefficientSpace)
open Yamabe.MomentMap.Stabilizer
open Spinor

private def spin (g : SpecialUnitaryRotation) : Sp1 :=
  Sp1.ofAB g.a g.b (by simpa [pow_two] using g.unitary)

private theorem doublet (g : SpecialUnitaryRotation) (u : Fin 2 → ℂ) (a) :
    spin2 g u a = ∑ i, Sp1.mat (spin g) a i * u i := by
  fin_cases a <;> simp [spin2, spin, Fin.sum_univ_two]

private theorem triplet (g : SpecialUnitaryRotation) (u : Fin 3 → ℂ) (a) :
    spin3 g u a = ∑ i, square (Sp1.mat (spin g)) a i * u i := by
  fin_cases a <;> simp [spin3, spin, square, Fin.sum_univ_three] <;> ring

private theorem toMomentCoordinates_turn (x : Spinor) (k : Fin 3) (g : SpecialUnitaryRotation) :
    toMomentCoordinates (gaugeLift0 (CoveringGaugeGroup.incl k (spin g)) x) = turn k g (toMomentCoordinates x) := by
  have de (d) : diagEntry 1 d = 1 := by fin_cases d <;> simp [diagEntry]
  funext w
  rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases k <;>
    simp [-Fin.sum_univ_two, gaugeLift0_inl, gaugeLift0_inr, turn, de, Matrix.one_apply, doublet, triplet]

private theorem comp (g h : CoveringGaugeGroup) (x : Spinor) :
    gaugeLift0 (g*h) x = gaugeLift0 g (gaugeLift0 h x) := by rw [map_mul]; rfl

private theorem of_steps {x : Spinor} {w : CoefficientSpace}
    (h : RotationEquivalent (toMomentCoordinates x) w) :
    ∃ a : CoveringGaugeGroup, toMomentCoordinates (gaugeLift0 a x) = w := by
  induction h with
  | refl => exact ⟨1, by rw [map_one]; rfl⟩
  | step _ k g ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨CoveringGaugeGroup.incl k (spin g) * a, by
      rw [comp, toMomentCoordinates_turn]⟩

theorem toMomentCoordinates_phased (i : CalibratedOrbit) (d : DiagonalTorus) :
    toMomentCoordinates (gaugeLift0 (DiagonalTorus.lift d) i.v) = phased d i.coord := by
  funext w
  simp [gaugeLift0_lift, phased]

theorem classify (x : Spinor)
    (hm : GaugeAlgebra.node (some 1) (moment x 0) = moment x 0)
    (hr : moment x 1 = 0)
    (hi : moment x 2 = 0)
    (hx : ‖x‖ = 1) (he : ‖moment x 0‖ = 1) :
    x ∈ CalibratedOrbit.all := by
  obtain ⟨i,d,h⟩ := equality (constrained_toMomentCoordinates x hm hr hi)
    (by rw [normSq_toMomentCoordinates, hx, one_pow])
    (by rw [bNorm_toMomentCoordinates, hm, he, one_pow])
  obtain ⟨a,ha⟩ := of_steps h
  have e := toMomentCoordinates.injective ((toMomentCoordinates_phased i d).trans ha.symm)
  apply Set.mem_iUnion.mpr
  refine ⟨i, a⁻¹ * DiagonalTorus.lift d, ?_⟩
  dsimp only
  rw [comp, e,
    ← comp, inv_mul_cancel, map_one]
  rfl

/-- Phase compensation follows by exponentiating the grade. -/
theorem phase_lift (i : CalibratedOrbit) (t : ℝ) :
    i.phaseLift (Real.fourierChar t) = DiagonalTorus.lift (TorusAngles.diag (t • orbitWeightAngles i)) := by
  apply CoveringGaugeGroup.ext
  · intro k; cases i <;> fin_cases k <;>
      simp [CalibratedOrbit.phaseLift, orbitWeightAngles, TorusAngles.diag_apply]
  · cases i <;> simp [CalibratedOrbit.phaseLift, orbitWeightAngles, TorusAngles.diag_apply, AddChar.map_neg_eq_inv]

theorem phase_v0 (i : CalibratedOrbit) (z : Circle) :
    gaugeLift0 (i.phaseLift z) i.v = (z:ℂ) • i.v := by
  obtain ⟨t,rfl⟩ := turns_exp_surj z
  refine Spinor.ext fun w => ?_
  rw [phase_lift, gaugeLift0_lift, Weight.char_diag, Spinor.smul_apply]
  by_cases h : i.v w = 0
  · rw [h, mul_zero, mul_zero]
  rw [map_smul, weight i w h, smul_eq_mul, mul_one]

end Yamabe.Monopole.Orbit

end

end OAI
