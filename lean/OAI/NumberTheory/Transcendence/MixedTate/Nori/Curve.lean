module

public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.MixedTate.AV.MarkCell
public import OAI.NumberTheory.Transcendence.Basic

/-! # Smooth connected curves over qbar and compactifications

For work on Nori motives.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

abbrev qfiber : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

/-- Smooth connected curve. -/
structure IsCurve (U : SchFT qbar) : Prop where
  smooth : Smooth U.π
  dim (x : U.X) : U.π.rdim x = 1
  conn : PathConnectedSpace (U.pt qfiber)

/-- Smooth connected projective curve. -/
structure IsCompactCurve (X : SchFT qbar) : Prop extends IsCurve X where
  projective : IsProjective X.π


variable {U X : SchFT qbar} {I : Type} [Finite I]

/-- Data on a compactification of a smooth curve, with boundary labelled by I. -/
structure IsCurveCap (d : I → (SFT.base (Sp qbar) ⟶ X)) (j : U ⟶ X) : Prop where
  curve : IsCurve U
  compact : IsCompactCurve X
  pair : SFT.TruePair (SFT.markMap d) j

lemma IsCurveCap.pdPair {d : I → (SFT.base (Sp qbar) ⟶ X)} {j : U ⟶ X}
    (h : IsCurveCap d j) : SFT.PDPair (SFT.markMap d) j 1 where
  toTruePair := h.pair
  proper := by have := h.compact.projective; exact IsProjective.isProper _
  smooth := h.curve.smooth
  dim := h.curve.dim

/-- Bundled compactification. -/
structure CurveCap (U : SchFT qbar) where
  X : SchFT qbar
  ι : Type
  [fin : Finite ι]
  d : ι → (SFT.base (Sp qbar) ⟶ X)
  j : U ⟶ X
  good : IsCurveCap d j

attribute [instance] CurveCap.fin


/-- Existence of compactifications, and opens in a compact curve.
Assembly node. -/
class CurveCaps : Prop where
  compactify {U : SchFT qbar} [IsQuasiProjective U.π] :
    IsCurve U → Nonempty (CurveCap U)
  cut {X : SchFT qbar} (h : IsCompactCurve X) {I : Type} [Finite I]
      {d : I → (SFT.base (Sp qbar) ⟶ X)} (inj : Function.Injective d) :
    ∃ (U : SchFT qbar) (j : U ⟶ X), IsCurveCap d j

end OAI.NumberTheory.Transcendence.MixedTate
