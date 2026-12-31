module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! Instances for closed subgroups. -/

public section

namespace OAI.Topology.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (H : ClosedSubgroup G)

instance [IsTopologicalGroup G] : IsTopologicalGroup H :=
  inferInstanceAs (IsTopologicalGroup (H : Subgroup G))

instance [LocallyCompactSpace G] : LocallyCompactSpace H :=
  H.isClosed'.locallyCompactSpace

instance [SecondCountableTopology G] : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology (H : Set G))

end OAI.Topology.Langlands
