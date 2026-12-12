module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.OpMatrix
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary

/-!
# André MT input
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Cell Groups

/-- On H₁ of any abelian variety plus ℚ(1), any multiplicative operation
acts through Mumford–Tate. -/
def OpMT : Prop :=
  ∀ [HBFinite] (g : Op)
    {A : AGp (Sp qbar)} (hA : A.AbVar)
    {n : Type} [DecidableEq n] [Fintype n]
    (r : (single A.alg).Frames (algebraMap qbar ℂ) 1 n),
    glSum (glDual (g.gl (SP.av hA) (ordinaryBasis A.alg _ 1 r.b)), g.chi • 1)
      ∈ (r.hsys.dual.sum hTate).mt id

end OAI.NumberTheory.Transcendence.MixedTate.Andre
