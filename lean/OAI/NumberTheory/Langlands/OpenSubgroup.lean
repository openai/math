module

public import OAI.NumberTheory.Langlands.ContinuousMonoidHom

/-! Instances for bundled open subgroups. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.OpenSubgroup
open _root_.OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (H : OpenSubgroup G)

instance [IsTopologicalGroup G] : IsTopologicalGroup H :=
  inferInstanceAs (IsTopologicalGroup H.toSubgroup)

instance [IsTopologicalGroup G] [CompactSpace G] : CompactSpace H :=
  isCompact_iff_compactSpace.mp H.isClosed.isCompact

open TopologicalSpace in
instance [SecondCountableTopology G] : SecondCountableTopology H :=
  (inferInstance : SecondCountableTopology (H : Set G))

end OAI.NumberTheory.Langlands.OpenSubgroup
