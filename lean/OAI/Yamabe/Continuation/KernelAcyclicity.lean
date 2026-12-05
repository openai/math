module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.Continuation.LocalSplitting
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Metrizable.Basic
import OAI.Yamabe.Continuation.GroupPeriodicity
import OAI.Yamabe.Continuation.VanishingCriterion

namespace OAI

/-! Acyclicity of the kernel of a locally split map. -/

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace

public theorem acyclic_ker {E G : Type}
    [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
    [MetrizableSpace E] [ContractibleSpace E]
    [TopologicalSpace G] [Group G] [MetrizableSpace G]
    [StronglyLocallyContractibleSpace G] [PathConnectedSpace G]
    (p : E →ₜ* G) (loc : HasLocalSections p)
    (conn : PathConnectedSpace p.ker) (h : Acyclic G) : Acyclic p.ker := by
  let := conn
  exact acyclic_iff_pos.mpr (Hirsch.bound_ker p loc (acyclic_iff_pos.mp h))

end Yamabe.Continuation.RationalCohomology

end OAI
