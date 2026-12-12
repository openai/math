module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow

/-! # Regularity input for Betti cohomology of schemes -/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

class AnRegular : Prop where
  regular {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) : BettiRegular (X.pt s)
  finite {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) : MVFinite (X.pt s)

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

open OAI.NumberTheory.Transcendence.Betti

variable [AnRegular] {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

lemma bettiRegular : BettiRegular (X.pt s) := AnRegular.regular X s

lemma mvFinite : MVFinite (X.pt s) := AnRegular.finite X s

end AlgebraicGeometry.SFT
