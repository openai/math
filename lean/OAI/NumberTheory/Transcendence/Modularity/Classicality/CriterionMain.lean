module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionIntegral
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionFinite
import OAI.NumberTheory.Transcendence.Modularity.Classicality.Growth

/-!
# Classicality criterion
-/

namespace OAI.NumberTheory.Transcendence.Modularity.Classicality

open Rigidity

public theorem Criterion.assemblyStep [Recognize] : Criterion := by
  classical
  constructor
  intro a a0 a1 hi hg t hr p ι approx
  obtain ⟨B,s,hs,r⟩ := small_rank hi hg approx
  have hint : PowerSeries.mk a ∈ integral := mem_integral.mpr (by simpa using hi)
  have rel := relation_exists hs hint r
  obtain ⟨P⟩ := Nat.find_spec rel
  have hmin : P.Minimal := fun _ => Nat.find_min rel
  have elim := P.eliminate hmin hint (by simpa using a1) (by simpa using hg)
    (t := t) (by simpa using hr)
  obtain ⟨hw,he⟩ := fromHasQ (series_expansion a0 hg)
  exact Recognize.finite a0 a1 hg hr (by simp)
    (finite_orbit P hmin elim ⟨series a, hw⟩
      (PowerSeries.ext (fun n => (he n).trans (PowerSeries.coeff_mk ..).symm)))

end OAI.NumberTheory.Transcendence.Modularity.Classicality
