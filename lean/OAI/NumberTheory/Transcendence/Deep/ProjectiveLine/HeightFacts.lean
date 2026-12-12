module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-! # The dimension facts for SchFT induction -/

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.ResolutionInduction

private lemma below_nat (d : WithBot ℕ∞) (h : d < ⊤) :
    ∃ n : ℕ, d < ↑(n : ℕ∞) := by
  induction d with
  | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
  | coe d =>
    lift d to ℕ using (WithBot.coe_lt_coe.mp h).ne
    exact ⟨d + 1, WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self d)⟩

public theorem HeightFacts.assemblyStep : HeightFacts where
  bounded X := by
    obtain ⟨n, h⟩ := below_nat _ X.π.topologicalKrullDim_lt_top
    exact ⟨n, fun x => WithBot.coe_lt_coe.mp ((Scheme.height_le_dim x).trans_lt h)⟩
  open_height {K} _ {_ Y} f _ x := Y.π.height_eq_of_isOpenImmersion f.hom x

end OAI.NumberTheory.Transcendence.ResolutionInduction
