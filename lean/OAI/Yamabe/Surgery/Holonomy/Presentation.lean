module

public import OAI.Yamabe.Surgery.Holonomy.PresentationData
import OAI.Yamabe.Surgery.FrameHolonomy.Descent

namespace OAI

namespace Yamabe.Surgery.Holonomy

open DiscreteConnection

public theorem exists_pathRelations {G : Type} [Group G] {A : blockManifold → blockManifold → G}
    {S : Set blockManifold}
    (hS : ExteriorFacts S) (hA : Flat A S) :
    Nonempty (PathRelations A S) :=
  Yamabe.Surgery.FrameHolonomy.exists_pathRelations_aux hS hA

end Yamabe.Surgery.Holonomy

end OAI
