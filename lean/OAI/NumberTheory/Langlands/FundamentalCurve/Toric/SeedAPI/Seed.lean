module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.Valid

/-!
# Interface: toric return from comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp OC

/-- Toric return from comparison. -/
class SeedAPI : Prop where
  back {B : Base} [B.Valid] [B.R.Coherent] {s} (r : Realization s B)
    {G : Type} [Finite G] [Nonempty G] (S : SectorRay B G) (σ : Set Nat.Primes) :
    S.Good → S.r ∉ σ → Beacon (axes r) S σ → ReturnI (axes r) S σ

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
