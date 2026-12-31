module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject

/-!
# Bound on bounded marked input
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WTProgram
open AG AG.Space Ordnance Lab

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)]
    [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [WTProgram R]

structure InjectBound (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) : Prop where
  bound {a} (x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
      0 < r → (∀ u, r ≤ y u) →
      ∀ z, ‖run A d i j e μ (MarkCH.inject A.D.wtRep x z)‖ ≤ C * m / r ^ j * ‖z‖

end WTProgram
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
