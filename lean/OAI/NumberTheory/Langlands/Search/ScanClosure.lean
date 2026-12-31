module

public import OAI.NumberTheory.Langlands.Search.ScanResults.ScanApi
import OAI.NumberTheory.Langlands.Search.LiftClosure
import OAI.NumberTheory.Langlands.UFrame.ApproxTendsto
import OAI.NumberTheory.Langlands.Search.Asymptotic

/-! Closure of the `ScanResults` block. -/

namespace OAI.NumberTheory.Langlands.Search

private theorem scanResultsOf [LiftResults] : ScanResults where
  rank {g n} p hc {L S} _ _ _ _ _ _ {H} hH F hF hgrid hcov z := by
    have := p.σ_pos hc
    have := p.Λ_pos hc
    have := hH.den_pos
    obtain ⟨G,r⟩ := hH.props.cogrid hF hgrid
    obtain ⟨E,e⟩ := hH.props.joint hF r
    let Y i := E.mkVar _ (e i)
    let X i := (p.Λ / p.σ) • Y i
    have scan : IsScan X := by
      intro i j
      have c : (Y i).cov (Y j) = (H (F i)).pair (H (F j)) := ((r i).pair (r j)).symm
      unfold X
      rw [GSpace.Var.cov_smul_left, GSpace.Var.cov_smul_right, c,
        hH.pair (hF i) (hF j), hcov]
      field_simp
    let s i := {x : Win g n → ℝ | high g n z ≤ x i}
    have ms (i) : UpperEvent (s i) := (r i).event_ge _
    have cut : G.cut (⋃ i, s i) = ⨆ i, (H (F i)).ge (high g n z) :=
      (G.cut_iUnion ms).trans (iSup_congr fun i => (r i).cut_ge _)
    rw [← cut, G.rk_cut (.iUnion ms), ← scan.prob]
    congr 1
    ext x
    rw [Set.mem_iUnion]
    refine exists_congr fun i => ?_
    change high g n z ≤ x i ↔ target g n z ≤ p.Λ / p.σ * x i
    rw [high_eq p hc]
    field_simp
  bounds := pScan_bounds
  ratio U g n hn z := by
    have t := (pScan_ratio g z).comp hn
    exact U.near_std_iff.mpr t

public theorem scanResults : ScanResults := by
  let := liftResults
  exact scanResultsOf

end OAI.NumberTheory.Langlands.Search
