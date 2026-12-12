module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Pair conditions for duality

Here an SFT pair with complement is given by two morphisms
`i : D ⟶ X`, `j : U ⟶ X`; D intended closed, U open complement.
`TruePair i j`. Also the good conditions for Poincaré duality
(open vs pair) and for Thom (supports on closed part).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u

variable {S : Scheme.{u}} {D U X : SFT S}

/-- Closed and open complements. -/
structure TruePair (i : D ⟶ X) (j : U ⟶ X) : Prop where
  closed : IsClosedImmersion i.hom
  openImm : IsOpenImmersion j.hom
  range : Set.range j.hom = (Set.range i.hom)ᶜ

/-- A proper pair with smooth complement of pure dimension d. -/
structure PDPair (i : D ⟶ X) (j : U ⟶ X) (d : ℕ) : Prop extends TruePair i j where
  proper : IsProper X.π
  smooth : Smooth U.π
  dim (x : U.X) : U.π.rdim x = d

/-- A smooth closed subscheme of pure codimension r. -/
structure ThomPair (i : D ⟶ X) (j : U ⟶ X) (r : ℕ) : Prop extends TruePair i j where
  smooth : Smooth X.π
  smooth_closed : Smooth D.π
  codim (x : D.X) : X.π.rdim (i.hom x) = D.π.rdim x + r

open Scheme.IdealSheafData

lemma Hom.truePair_vanishingIdeal (j : U ⟶ X) [IsOpenImmersion j.hom] :
    TruePair (X.closedImm (vanishingIdeal j.hom.opensRange.compl)) j where
  closed := inferInstance
  openImm := inferInstance
  range := by
    rw [closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]
    exact (compl_compl (Set.range j.hom)).symm

variable [IsLocallyNoetherian S]

lemma truePair_closedImm (X : SFT S) (I : X.X.IdealSheafData) :
    TruePair (X.closedImm I) (X.openImm I.support.compl) where
  closed := inferInstance
  openImm := inferInstance
  range := by rw [openImm_hom, closedImm_hom, Scheme.Opens.range_ι, range_subschemeι]; rfl

/-- Open off the scheme-theoretic image. -/
abbrev Hom.off (i : D ⟶ X) : SFT S :=
  X.openSub i.hom.ker.support.compl

abbrev Hom.offImm (i : D ⟶ X) : i.off ⟶ X := X.openImm _

lemma Hom.truePair_offImm (i : D ⟶ X) [IsClosedImmersion i.hom] :
    TruePair i i.offImm where
  closed := inferInstance
  openImm := inferInstance
  range := by
    rw [offImm, openImm_hom, Scheme.Opens.range_ι, TopologicalSpace.Closeds.coe_compl,
      Scheme.Hom.support_ker, i.hom.isClosedMap.isClosed_range.closure_eq]

end AlgebraicGeometry.SFT
