module

public import OAI.Probability.Langlands.Amal.Sections
import OAI.Probability.Langlands.Amal.OrbitFactor
import OAI.Probability.Langlands.Amal.Projectors.Prism
import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.Meter.MulJoint
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Split cocycles imply section descent
-/

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac
open Meter WireSys Projectors

section

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [LengthComplete A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
  (j : TFun A B) (hj : j.toAF.Scales 1)
  {W : A}
  {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [StandardBorelSpace G]

private theorem send_edge (u : Stamp W G) :
    mapPair j hj u.edge = (send j hj u).edge := by
  have h := (u.commute_cyl_lcyl u).inv_right.joint
  unfold edge cross
  rw [← pair_cyl, ← pair_lcyl]
  rw [pair_via, pair_via, pair_via]
  unfold via
  rw [h.push_mul, (h.push _).push_mul, push_inv, push_inv]

end

public theorem split_descent : SplitDescentAPI := by
  constructor
  intro A B _ _ _ _ _ _ _ _ _ _ j hs hj G V _ _ _ _ _ _ _ _ _ _ _ _ W R p v hp hv
  obtain ⟨u, hu⟩ := hs G W p hp
  change p = u.edge at hu
  subst p
  let := TopologicalSpace.metrizableSpaceMetric G
  rw [send_edge] at hv
  have hw : 0 < (ofCategory B).mass (j W) := by
    rw [mass_ofCategory, hj.len_eq, ← mass_ofCategory]
    exact hp.pos
  obtain ⟨a, rfl⟩ := orbitPt_all hw hv
  refine ⟨tUnit A, _, orbitPt_section u a ?_, ?_⟩
  · rw [mass_ofCategory, len_tUnit]
  · unfold Agree
    rw [pair_lcyl, cyl13_lcyl]
    unfold send
    rw [orbitPt_push]

end OAI.Probability.Langlands.Amal

