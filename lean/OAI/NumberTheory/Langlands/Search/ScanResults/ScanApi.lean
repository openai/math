module

public import OAI.NumberTheory.Langlands.Search.Scan
public import OAI.NumberTheory.Langlands.Search.Lift
public import OAI.NumberTheory.Langlands.Grid.Cogrid
public import OAI.NumberTheory.Langlands.UFrame.OrderedRing
public import OAI.Analysis.Langlands.Approx

/-! Scan probability facts used outside the lower estimate proof. -/

public section

namespace OAI.NumberTheory.Langlands.Search
open scoped _root_.OAI.Analysis.Langlands
open Filter

class ScanResults : Prop where
  rank {g n : ℕ} (p : Cfg g n) (hc : 0 < p.c)
      {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
      [CompleteLattice S] [Ranked S] [CutOK S]
      {H : Score L → Score S} (hH : IsGLift p.Λ H)
      (F : Win g n → Score L) (hF : ∀ i, (F i).L2) (hgrid : Grid.Cogrid F)
      (hcov : ∀ i j, (F i).pair (F j) = den L * p.σ ^ 2 * overlap g n i j)
      (z : ℝ) :
    rk (⨆ i, (H (F i)).ge (high g n z)) = pScan g n z
  bounds (g : ℕ) :
    ∀ᶠ n in atTop,
      0 < pScan g n 0 ∧
      tailBase g n * T g n / (B n : ℝ) ^ 10 ≤ pScan g n 0 ∧
      pScan g n 0 ≤ tailBase g n * T g n * (B n : ℝ) ^ 10
  ratio {I : Type} (U : UFrame I) (g : ℕ) (n : I → ℕ) (hn : Tendsto n U.f atTop) (z : ℝ) :
    U.cls (fun i => pScan g (n i) z / pScan g (n i) 0) ≈ₙ U.std (Real.exp (-z))

end OAI.NumberTheory.Langlands.Search
