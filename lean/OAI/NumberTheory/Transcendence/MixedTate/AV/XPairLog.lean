module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XAnalyticLog
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge

/-! # Logarithmic periods in relative cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Analytic

class PairLog : Prop where
  periods {K : Type} [Field K] (S : SNC K)
    {Y : SchFT K} [Smooth Y.π] [IsQuasiProjective Y.π]
    (f : Y ⟶ S.U) (σ : K →+* ℂ) :
      ∃ h, ∀ x ∈ (pair f).F σ 1 1,
        pairB (Sp.pt σ) ℂ 1 f x ∈ logPeriods (S.j.an (Sp.pt σ)) (f.an (Sp.pt σ)) h

end OAI.NumberTheory.Transcendence.Cell
