module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.TorusCap.Bochner.Definitions
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation

namespace OAI

/-! Compatibility of geometric and packed boundary fields. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.Bochner.KernelIdentity
open Yamabe Manifolds Monopole Gauge Boundary.Collar
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
include E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- The pullback after expressing one-forms with the solder agrees
with the physical readout on every vector frameL v. -/
private theorem cutVar_fst (h : CollarCompatible t B q) (u : Configuration X)
    (z : Cyl) (hz : z ∈ t.domain) (v : TangentFiber Cyl) :
    (cutVar t B u z).1 v =
      ((B.push fullSymbol.ρ).inTubeFrame t (fun x => domainIdentification q.solderForm x (u x)) z).1 (Hexagonal.frameL v) := by
  change SpinGaugeGroup.adGauge (B.frame z)⁻¹ ((u (t z)).1 (diffWithin t t.domain z v)) =
    (SpinGaugeGroup.adGauge (B.frame z)).symm ((u (t z)).1
      ((q.solderForm (t z)).inverse (SpinGaugeGroup.rotRep (B.frame z) (Hexagonal.frameL v))))
  have hw : SpinGaugeGroup.rotRep (B.frame z) (Hexagonal.frameL v) = _ :=
    (h.equation_on_collar.theta z hz v).symm

  have hi : (q.solderForm (t z)).IsInvertible :=
    (h.validEquation.solder _ (Set.mem_univ _)).2.self_of_nhdsWithin (Set.mem_insert _ _)
  rw [hw, hi.inverse_apply_self, map_inv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem cutVar_snd (B : FramedBundle X Tor3 SpinGaugeGroup) (q : Equation X)
    (t : Tube X Tor3) (u : Configuration X)
    (z : Cyl) :
    (cutVar t B u z).2 =
      ((B.push fullSymbol.ρ).inTubeFrame t (fun x => domainIdentification q.solderForm x (u x)) z).2 := by
  change SpinGaugeGroup.pos (B.frame z)⁻¹ ((u (t z)).2) =
    (SpinGaugeGroup.pos (B.frame z)).symm ((u (t z)).2)
  rw [map_inv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem cutV_pack (h : CollarCompatible t B q) (u : Configuration X) (z : Cyl)
    (hz : z ∈ t.domain) :
    variationLocal t B u z =
      packConfiguration ((B.push fullSymbol.ρ).inTubeFrame t (fun x => domainIdentification q.solderForm x (u x)) z) := by
  have key (i : Fin 4) := cutVar_fst h u z hz (Hexagonal.col i)
  simp only [Hexagonal.frameL_col] at key
  rw [variationLocal, Function.comp_apply, pack_apply, packConfiguration_apply]
  refine congrArg₂ BoundaryFiber.mk (key 0) (congrArg₂ TangentialFiber.mk ?_ (cutVar_snd B q t u z))
  funext i
  simpa only [Hexagonal.col_succ] using key i.succ

end Yamabe.TorusCap.Bochner.KernelIdentity

end OAI

namespace OAI

/-!
# Packed vs physical traces
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.TorusCap.Bochner

open Yamabe Manifolds Monopole Gauge Boundary.Collar
open scoped Yamabe.NormedInstances

venues X E
include E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
/-- The primal trace identification sees precisely the physical
components of a linear field variation. -/
theorem cutV_pack (h : CollarCompatible t B q) (u : Configuration X) (z : Cyl) (hz : z ∈ t.domain) :
    variationLocal t B u z =
      packConfiguration ((B.push fullSymbol.ρ).inTubeFrame t (fun x => domainIdentification q.solderForm x (u x)) z) :=
  KernelIdentity.cutV_pack h u z hz

end Yamabe.TorusCap.Bochner

end

end OAI
