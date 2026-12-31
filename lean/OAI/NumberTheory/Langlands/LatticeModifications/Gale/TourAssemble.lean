module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSeason
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourChart
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
import OAI.AlgebraicGeometry.Langlands.Berk.Cp
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.Fr.ClaspExact
import OAI.NumberTheory.Langlands.Fr.RibbonExact

/-!
# Pricing tour sweeps: assembly with explicit project APIs
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands

open Fr Digit

theorem soundAPI_of (curves : ∀ p, Berk.Curves (K p)) : SoundAPI := by
  constructor
  intro F _ _ S p l y v Z ι _ J e X x u h ε f hf
  refine ⟨_, fun hc z hz => ?_, hf⟩
  have := curves p
  obtain ⟨c, ht, ha⟩ := Berk.Curves.chart hc hz
  exact ⟨c, ht, h.chart c ha _ (c.e.map_target ht)⟩

theorem assembled [HaveKinematics] [HaveBridge] [ShellAPI]
    (clasp : ∀ p : Nat.Primes, ClaspAPI p.val)
    (shape : ∀ p : Nat.Primes, ShapeAPI p.val)
    (curves : ∀ p, Berk.Curves (K p)) : TourAPI := by
  have := rowAPI_of clasp shape
  have := soundAPI_of curves
  have := meterAPI
  exact tourAPI_of

theorem via_shared [HaveKinematics] [HaveBridge] [ShellAPI] [Berk.CurvesAPI] : TourAPI := by
  refine assembled (fun p => ?_) (fun p => Fr.shapeAPI _) (fun p => Berk.curves_tilt _)
  have := Fr.api p
  have := Fr.ribbonAPI p
  exact Fr.claspAPI p

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
