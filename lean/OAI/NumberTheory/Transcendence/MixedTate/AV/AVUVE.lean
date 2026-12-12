module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

/-!
# Vector extensions of abelian varieties

Intermediate node. See `UVE` for more general theory.
-/

public section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class AVUVETheory : Prop where
  exists_balanced {k : Type} [Field k] {A : AGp (Sp k)}
      (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ E : A.VecExt, E.Universal ∧ E.total.Balanced s

end OAI.NumberTheory.Transcendence.AGp
