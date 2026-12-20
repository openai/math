module

public import OAI.NumberTheory.EllipticRank
public import OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness

open EllipticRank

/-- For a rational elliptic curve, Sha is finite and the order of vanishing
of its Hasse–Weil L-function at one bounds its Mordell–Weil rank. -/
public theorem finite_sha_and_rank_le (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    Finite (Sha E) ∧
    ∃! L : ℂ → ℂ, IsLFunction E L ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal) := by
  obtain ⟨⟨L, hL, unique⟩, bound⟩ := EllipticRank.upper E hE
  exact ⟨main E hE, L, ⟨hL, (bound L hL).2⟩, fun L' h => unique L' h.1⟩

end OAI.NumberTheory.ShaFiniteness
