module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Corridor

/-! # Forecast-to-exchange criterion -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
open Euler Filter

class Polar : Prop where
  corridor {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law] {T : Table g f U}
      {H : T.Sky} {e : Spool f U}
      (u : T.XP e H.x) (y : T.Y e)
      {ψ : y.hall.cat → ℂ} (φ : ℂ →L[ℝ] ℝ) {a : ℝ}
      (symbol : MvPolynomial (Option T.F) ℂ)
      {Ω : Worth.Mask S} {r : Offset S.n K → ℂ} :
    let j := T.game u y (φ ∘ ψ) a symbol
    H.Issued → H.Forecast y ψ a Ω r →
    a ≠ 0 → (∃ n, ∀ Z, (j.χ Z).totalDegree ≤ n) →
    NormalSymbol j.i j.axis j.m j.a j.symbol →
    IsCharge j.ψ → Sponsor y T.m j.ψ →
    (∀ z, z ∈ y.O.L.tube → (y.O.venue.P.price z).DirectComplete) →
    Corridor j.batch Ω T.rates.κ (φ ∘ r)

  bounded {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law] {T : Table g f U}
      {H : T.Sky} {e : Spool f U} (y : T.Y e)
      (ψ : y.hall.cat → ℂ) (φ : ℂ →L[ℝ] ℝ) :
    H.Issued →
    IsCharge (φ ∘ ψ) → Sponsor y T.m (φ ∘ ψ) →
    (∀ z, z ∈ y.O.L.tube → (y.O.venue.P.price z).DirectComplete) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℚ in atTop, ∀ p, H.y p →
      ∀ fee, Glacier.Quote p.k U T.G T.a T.recd T.c y.O.root ψ n fee →
        |φ fee| ≤ C * (n : ℝ)^T.m

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
