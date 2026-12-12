module

public import OAI.Yamabe.Polarization.Basic
public import OAI.Yamabe.Monopole.AdjointPolarization
public import OAI.Yamabe.Monopole.SpinorPolarization
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.GaugeAd
import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Monopole.SpinGaugeAdjoint

/-!
The standard complex structures on adjoint fields and spinors together give a polarization
fixed by the diagonal torus.
-/

namespace OAI

public noncomputable section

namespace Yamabe.Polarization
open Monopole Index.GaugeSign
open scoped Quaternion Yamabe.NormedInstances

/-- Reference symbol symmetry. -/
@[expose] def reference : SymbolAction := (GaugeAlgebra.referenceStructure, Spinor.referenceStructure)

theorem reference_fst : reference.1 = GaugeAlgebra.referenceStructure := rfl
theorem reference_snd : reference.2 = Spinor.referenceStructure := rfl

theorem isFiberPolarization_reference : IsFiberPolarization reference where
  square := Prod.ext GaugeAlgebra.referenceStructure_sq Spinor.referenceStructure_sq
  commutes_with_scalar := Spinor.referenceStructure_comm

/-- Identify the rotated structure for a lifted group element by intertwining
in both representations. Spin factor can be ignored. -/
theorem changeFrame_proj_reference {s : Spin4} {g : CoveringGaugeGroup} {p : SymbolAction}
    (ha : ∀ x : GaugeAlgebra, p.1 (CoveringGaugeGroup.ad g x) = CoveringGaugeGroup.ad g (GaugeAlgebra.referenceStructure x))
    (hb : ∀ v : Spinor, p.2 (Spinor.gaugeLift g v) = Spinor.gaugeLift g (Spinor.referenceStructure v)) :
    changeFrame (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) reference = p := by
  suffices h : p * fiberAction (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) = fiberAction (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) * reference by
    rw [changeFrame_def, ← h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  apply Prod.ext
  · refine ContinuousLinearMap.ext fun x => ?_
    change p.1 (SpinGaugeGroup.adGauge _ x) = SpinGaugeGroup.adGauge _ (GaugeAlgebra.referenceStructure x)
    simpa only [SpinGaugeGroup.adGauge_proj, GaugeGroup.ad_proj] using ha x
  · have act (w : Spinor) :
        SpinGaugeGroup.pos (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) w =
          Spinor.gaugeLift g (Spinor.scalar (s.1 : ℍ) w) := by
      simp only [SpinGaugeGroup.pos_proj_apply, Spinor.gauge_proj, Spinor.spin_def,
        Spinor.gaugeLift_scalar]
    refine ContinuousLinearMap.ext fun v => ?_
    change p.2 (SpinGaugeGroup.pos _ v) = SpinGaugeGroup.pos _ (Spinor.referenceStructure v)
    rw [act, act, hb]
    exact congrArg _ (DFunLike.congr_fun (Spinor.referenceStructure_comm _).eq v)

theorem changeFrame_spinDiag (s : Spin4) (d : DiagonalTorus) : changeFrame
    (SpinGaugeGroup.proj (s, d.gauge)) reference = reference := by
  change changeFrame (SpinGaugeGroup.proj (s, GaugeGroup.proj (DiagonalTorus.lift d))) reference = reference
  apply changeFrame_proj_reference
  · have ad (a : Axis) (x : GaugeAlgebra) :
        GaugeAlgebra.root a (CoveringGaugeGroup.ad (DiagonalTorus.lift d) x) = (a.char d : ℂ) * GaugeAlgebra.root a x :=
      GaugeAlgebra.root_ad_aux d _ _ (by simp) (CoveringGaugeGroup.last_ad _ _) a
    intro x
    apply GaugeAlgebra.root_ext
    intro a
    rw [reference_fst, GaugeAlgebra.root_referenceStructure, ad, Axis.char_polarizationAxis, ad, GaugeAlgebra.root_referenceStructure, mul_left_comm]
  · intro v
    change Spinor.referenceStructure (Spinor.Polar.diagonal d v) = Spinor.Polar.diagonal d (Spinor.referenceStructure v)
    ext w : 1
    simp only [Spinor.referenceStructure_apply, Spinor.Polar.diagonal_apply]
    exact mul_left_comm _ _ _

end Yamabe.Polarization

end

end OAI
