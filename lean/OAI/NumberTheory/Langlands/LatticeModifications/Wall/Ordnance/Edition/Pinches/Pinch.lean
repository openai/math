module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico

/-!
# Price transfer over arch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Lab

namespace Ordnance.Edition
variable {R : Roster} {S S' : Shape R} {σ τ : Type} [Finite σ]
  {A : Ordnance S} {O : Layer S} {O' : Layer S'} {T' : Trait S'} {M : Model O A.T}
  {U : Space R.k} {src : U ⟶ M.space}

/-- The high-side edition charges low-side chamber prices over the arch.
For each width we witness this by a single price on the source
special fibre. -/
structure Pinches (E : A.Edition τ) (d : Dial S' σ)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (p : Arch M O' T' src) : Prop where
  nonneg {w} : 0 ≤ w → 0 ≤ rx g w
  lit {w} : 0 ≤ w → w ≠ 0 → rx g w ≠ 0
  eq (w) : ∃ β : EPicR M.special.gd,
    EPicR.pull (M.special.gd.restrictMap (M.gate src)) β =
      EPicR.pull p.spMap (d.price _ w) ∧
    ∀ {P} (X : A.Cell P) (_ : E.ok X) (f : X.M.Map M) (_ : f.layer.e = 1)
      (_ : X.M.act.Equivariant M.act f.map),
      EPicR.pull f.special.gdMap β = E.price X (rx g w)

end Ordnance.Edition

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
