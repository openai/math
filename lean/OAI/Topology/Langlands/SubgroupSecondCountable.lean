module

public import Mathlib.Topology.Bases
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Second countable topology instance for subgroups

The subtype instance only fires for subtypes presented by sets.
-/

public section

namespace OAI.Topology.Langlands

instance (priority := low) {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology (H : Set G))

end OAI.Topology.Langlands
