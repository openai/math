module

public import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Data
public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Continuation
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Oscillation

/-!
# Z:dyadic and Z:analytic from normalized Euler law
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open PNT Filter

theorem reduction [PeriodRings] [GeoWeightPurity] [OscPNT]
    (H : Presentations) : PartialPrimeTheorem := by
  let := twisted H
  intro F _ _ p _ X ι w S h
  have hw : X.HasWeight ι (-w) := (h.geom.hasWeight_iff ..).mpr (by
    simpa using h.weights)
  have law : HasTwistedPrimeLaw (ideals F) (partialTrace X ι w S) (X.tateMult w) := by
    apply (TwistedPrimeTheorem.geo ι w h.geom h.semisimple hw).congr
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact (ite_eq_right (show v ∉ S from hv)).symm
  obtain ⟨_, hd⟩ := H _ ι w h.geom h.semisimple hw
  exact ⟨law, law.dyadic, hd.partialContinuation S h.good⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw
