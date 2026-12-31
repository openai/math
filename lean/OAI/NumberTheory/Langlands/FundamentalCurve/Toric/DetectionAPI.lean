module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedAPI.Seed

/-!
# Return from beacon hits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp OC

def HaveDetection : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.Coherent] {s} (r : Realization s B)
    {G : Type} [Finite G] [Nonempty G] (S : SectorRay B G) (σ : Set Nat.Primes),
    S.Good → S.r ∉ σ → BeaconHits (axes r) S σ → ReturnI (axes r) S σ

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
