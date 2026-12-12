module

public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import Mathlib.Topology.Homotopy.Contractible

/-! # Contractible open in a Poincaré duality pair (spec) -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

/-- A Poincaré duality pair with contractible open has rank one
in top degree and zero otherwise. -/
def PDContract : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ)
    {X Y U : SchFT K} (f : Y ⟶ X) (j : U ⟶ X) (d : ℕ),
    SFT.PDPair f j d →
    ContractibleSpace (U.pt (Sp.pt s)) →
    ∀ i : ℤ,
      Module.Finite ℚ (relCohom ℚ (f.an (Sp.pt s)) i) ∧
      Module.finrank ℚ (relCohom ℚ (f.an (Sp.pt s)) i) =
        if i = 2 * d then 1 else 0

end OAI.NumberTheory.Transcendence.Betti
