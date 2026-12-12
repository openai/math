module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.PowerBasis
public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Basic

/-! # External tokens for algebraic numbers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.External

open Polytime AlgebraicNumbers IntermediateField

/-- A defining irreducible polynomial with isolating box. Encoding of
`(cs,(rl,rh,il,ih))`: list of rational coefficients (ascending,
including the leading coefficient, no padding), open rectangle
(rl,rh) × (il,ih) of rationals isolating the root. -/
def root (z : ℂ) : Token :=
  FINDP code : List ℚ × Box, BoxCode z code

/-- List of rational coefficients starting at θ^0, length its degree. -/
def coord (θ z : ℂ) : Token :=
  FINDP cs : List ℚ, Coord θ z cs

/-- θ generates K (used with algebraicity / number field). -/
def primitive (K : IntermediateField ℚ ℂ) (θ : ℂ) : Prop :=
  K = ℚ⟮θ⟯

/-- Finite Galois table; each value according to a specified encoding.
Primitive generator θ (absolute); index rows by images in θ-coordinates. -/
def gal (K : IntermediateField ℚ ℂ) {A : Type*} (encode : A → Token)
    (f : GK K → A) : Token :=
  GIVE (θ : qbar) (rows : Finset (qbar × A)), requiring (GalTable K f θ rows)
    (root θ ⊞ₜ bag (fun row => coord θ row.1 ⊞ₜ encode row.2) rows)

end OAI.NumberTheory.Transcendence.PeriodRelations.External
