module

public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI

import OAI.NumberTheory.Langlands.IndSpec.CompactIso

/-! # Unitarity on the compact subgroup -/

open MeasureTheory

public section

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  (s : IndSpec G P M) [s.CompactSound] (τ : HilbRep M)

/-- The induced representation is unitary on K, even without a
unitarity hypothesis on the inducing representation. -/
lemma norm_ind_K (k : G) (hk : k ∈ s.K) (v : s.ind τ) :
    ‖(s.ind τ).ρ k v‖ = ‖v‖ := by
  let := s.compact
  let := borel s.K
  let : BorelSpace s.K := ⟨rfl⟩
  have h := s.compactModel τ
  refine h.dense.induction_on v
    (isClosed_eq ((s.ind τ).ρ k).continuous.norm continuous_norm) fun f => ?_
  rw [← encode_shift, h.norm_eq, h.norm_eq, kMean_eq, kMean_eq]
  congr 2
  exact integral_mul_right_eq_self (fun u : s.K => (‖f.val u‖ : ℂ) ^ 2) ⟨k, hk⟩

end OAI.NumberTheory.Langlands.IndSpec
