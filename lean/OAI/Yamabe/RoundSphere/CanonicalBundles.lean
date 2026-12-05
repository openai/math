module

public import OAI.Yamabe.Clutching.CanonicalBundle

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.RoundSphere.RoundGeometry

open Manifolds Monopole

venue X E4
variable {P : Bundle X SO4}

instance fact_canonical_good (r : RoundGeometry P) (n : Fin 3 → ℤ) : Fact
    ((r.canonical n).Regular ⊤) :=
  ⟨r.canonical_good n⟩

end Yamabe.RoundSphere.RoundGeometry

end

end OAI
