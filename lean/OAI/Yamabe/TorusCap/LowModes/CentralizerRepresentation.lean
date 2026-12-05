module

public import OAI.Yamabe.TorusCap.LowModes.Action
public import OAI.Yamabe.Monopole.TorusSmooth
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.Gauge.ActionRestriction

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge LowModes

private theorem exists_fixed_rep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (t : TorusAngles) (S : Submodule ℝ E) (R : GaugeGroup →G (E ≃L[ℝ] E))
    (h : ∀ x, x ∈ S ↔ R (DiagonalTorus.gauge t.diag) x = x) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) S,
      ∀ (g : CentralizerGroup t.roots) (x : S), (ρ.lin g x : E) = R g.val x := by
  -- A group element commuting with the holonomy preserves its fixed space.
  have hpres (g : CentralizerGroup t.roots) (x : E) (hx : x ∈ S) : R g.val x ∈ S := by
    have hcomm : Commute (DiagonalTorus.gauge t.diag) g.val := t.comm_cen g.val_mem
    rw [h]
    calc
      _ = R g.val (R (DiagonalTorus.gauge t.diag) x) :=
        congrArg (fun F : E ≃L[ℝ] E => F x) (hcomm.map R).eq
      _ = _ := congrArg (R g.val) ((h x).mp hx)
  let P := S.orthogonalProjectionOnto
  have hleft : Function.LeftInverse P S.subtypeL := fun x =>
    S.orthogonalProjectionOnto_mem_subspace_eq_self x
  let R' : SmoothRepresentation (CentralizerGroup t.roots) E := ⟨R.comp (CentralizerGroup.sub _)⟩
  have hi (g) (x : S) :
      S.subtypeL (P (R'.lin g (S.subtypeL x))) = R'.lin g (S.subtypeL x) :=
    congrArg S.subtypeL (hleft ⟨_, hpres g x x.2⟩)
  refine ⟨R'.retract P S.subtypeL hleft hi, fun g x => ?_⟩
  rw [SmoothRepresentation.retract_lin_apply]
  exact hi g x

public theorem exists_XRep (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (axialSpace t),
      ∀ (g : CentralizerGroup t.roots) (x : axialSpace t), (ρ.lin g x : GaugeAlgebra) = Lie.Ad GaugeGroup g.val (x : GaugeAlgebra) :=
  exists_fixed_rep t (axialSpace t) (Lie.Ad GaugeGroup) fun _ => LowModes.mem_axialSpace_iff

public theorem exists_ZRep (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (transverseSpace t),
      ∀ (g : CentralizerGroup t.roots) (z : transverseSpace t), (ρ.lin g z : ComplexAdjoint) = ComplexAdjoint.gauge g.val z :=
  exists_fixed_rep t (transverseSpace t) ComplexAdjoint.gauge fun _ => LowModes.mem_transverseSpace_iff

public theorem exists_WRep (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (spinorSpace t),
      ∀ (g : CentralizerGroup t.roots) (w : spinorSpace t), (ρ.lin g w : Spinor) = Spinor.gauge g.val w :=
  exists_fixed_rep t (spinorSpace t) Spinor.gauge fun _ => LowModes.mem_spinorSpace_iff

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModes
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

public theorem exists_axialRepresentation (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (axialSpace t),
      ∀ (g : CentralizerGroup t.roots) (x : axialSpace t), (ρ.lin g x : GaugeAlgebra) = Lie.Ad GaugeGroup g.val (x : GaugeAlgebra) :=
  LowModeAnalysis.exists_XRep t

public theorem exists_transverseRepresentation (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (transverseSpace t),
      ∀ (g : CentralizerGroup t.roots) (z : transverseSpace t), (ρ.lin g z : ComplexAdjoint) = ComplexAdjoint.gauge g.val z :=
  LowModeAnalysis.exists_ZRep t

public theorem exists_spinorRepresentation (t : TorusAngles) :
    ∃ ρ : SmoothRepresentation (CentralizerGroup t.roots) (spinorSpace t),
      ∀ (g : CentralizerGroup t.roots) (w : spinorSpace t), (ρ.lin g w : Spinor) = Spinor.gauge g.val w :=
  LowModeAnalysis.exists_WRep t

end Yamabe.TorusCap.LowModes

end OAI

namespace OAI

/-! Centralizer representations on soft spaces. -/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge

def axialRepresentation (t : TorusAngles) : SmoothRepresentation (CentralizerGroup t.roots)
    (axialSpace t) :=
  (exists_axialRepresentation t).choose

theorem axialRepresentation_coe (t : TorusAngles) (g : CentralizerGroup t.roots) (x : axialSpace t) :
    ((axialRepresentation t).lin g x : GaugeAlgebra) = Lie.Ad GaugeGroup g.val (x : GaugeAlgebra) :=
  (exists_axialRepresentation t).choose_spec g x

def transverseRepresentation (t : TorusAngles) : SmoothRepresentation (CentralizerGroup t.roots)
    (transverseSpace t) :=
  (exists_transverseRepresentation t).choose

theorem transverseRepresentation_coe (t : TorusAngles) (g : CentralizerGroup t.roots)
    (z : transverseSpace t) :
    ((transverseRepresentation t).lin g z : ComplexAdjoint) = ComplexAdjoint.gauge g.val z :=
  (exists_transverseRepresentation t).choose_spec g z

def spinorRepresentation (t : TorusAngles) : SmoothRepresentation (CentralizerGroup t.roots)
    (spinorSpace t) :=
  (exists_spinorRepresentation t).choose

theorem spinorRepresentation_coe (t : TorusAngles) (g : CentralizerGroup t.roots)
    (w : spinorSpace t) :
    ((spinorRepresentation t).lin g w : Spinor) = Spinor.gauge g.val w :=
  (exists_spinorRepresentation t).choose_spec g w

end Yamabe.TorusCap.LowModes

end

end OAI
