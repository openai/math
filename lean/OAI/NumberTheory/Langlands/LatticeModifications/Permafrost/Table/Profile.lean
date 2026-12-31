module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.TundraLaw

/-! # Auxiliary unary claims and play data -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

abbrev region (p : T.Pulse) : Geography (Width S) where
  reach := T.w
  κ := T.rates.κ
  P := T.rates.unary
  B := T.rates.peak
  η := p.v.mass
  R := T.rates.drip 1
  G := T.rates.debit 1

/-- Screen a chamber at a real component of a reading charge. -/
structure Screen (H : T.Sky) (e : Spool f U) where
  issued : H.Issued
  x : T.X e
  u : T.XP e H.x
  y : T.Y e
  ψ : y.hall.cat → ℂ
  φ : ℂ →L[ℝ] ℝ
  a : ℝ
  symbol : MvPolynomial (Option T.F) ℂ
  charge : IsCharge (φ ∘ ψ)
  sponsor : Sponsor y T.m (φ ∘ ψ)
  direct : ∀ z, z ∈ y.O.L.tube → (y.O.venue.P.price z).DirectComplete

namespace Screen

variable (C : Screen H e)

abbrev game := T.game C.u C.y (C.φ ∘ C.ψ) C.a C.symbol
abbrev d := T.pair C.x C.y

abbrev deposit :=
  Deposit C.x C.u C.y C.d C.game (region H.x) T.area T.s

include C in
lemma tundra [TundraLaw] {p} (hp : H.y p) :
    Tundra p.k e T.G T.a T.recd T.c :=
  TundraLaw.grant (C.issued.backedY hp) _ _

end Screen

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
