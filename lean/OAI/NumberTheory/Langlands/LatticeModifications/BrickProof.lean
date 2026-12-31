module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
import OAI.NumberTheory.Langlands.AG.DualGrassMass

/-! # Mass from projective law -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
    [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChowModelAPI k] [Grass.API] [FlatBasic k] [ChernAPI k] [ProjChowAPI k]
    [ChainOrientation p k n E] [PanelNormalization p k n E]

theorem brickMass : BrickMass p k n E where
  step s hs := by
    have hn := s.rank_le
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    let R := latSpace.red p k (m+1) s.factor
    have hr : R.HasRank (m+1) := latSpace.hasRank_red ..
    let e : (QC.pull (panel p k s)).obj (Grass.Q ..) ≅ panel.quotient .. := Grass.liftIso ..
    have hq := (Grass.hasRank_Q R s.grRank).isBundle
    rw [← chern_iso (hq.pull _) e, chern_pull hq, ← map_pow,
      ← Op.integral_post _ (grass_proper hr.isBundle _) (panel_bequiv ..).proper (panel_π ..),
      PanelNormalization.panel,
      show s.dim = m by simp [Step.dim,hs]]
    rcases show s.grRank = 1 ∨ s.grRank = m from by unfold Step.grRank; split <;> omega with h|h
    · rw [h]; exact ((projLaw hr).integral_pow (Nat.lt_succ_self m)).trans (ite_eq_left rfl)
    · rw [h]; exact Grass.dual_mass hr

end OAI.NumberTheory.Langlands.LatticeModifications.chain
