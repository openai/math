module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob

/-! # Frobenius scaling of chain orientation -/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type)
  [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

class ChainTempo : Prop where
  orient_F (d : ℤ) (σ : Equiv.Perm E) (u : List (Step n E))
      (s : IsPullback (chain.F p k d σ u) (chain.src ..) (chain.src ..) (latSpace.F p k n d σ)) :
    (chain.orient ..).base s = ((p : ℚ) ^ (-d * wordDim u : ℤ)) • chain.orient p k u

end OAI.NumberTheory.Langlands.LatticeModifications
