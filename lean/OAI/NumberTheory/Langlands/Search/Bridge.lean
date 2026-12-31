module

public import OAI.NumberTheory.Langlands.Search.Bonus
public import OAI.NumberTheory.Langlands.Prism.Prism

/-!
# Payments from prism specialization

Connection between local prism estimates and the savings needed at search time.
The angle bonus in one prism pays for a comparison when the two scaled scores
have close specializations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

/-- Angle bonus at one window. -/
def prismBonus {S X : Type} [CompleteLattice S] [Ranked S]
    [Lattice X] [Ranked X] [BT X] {o : X}
    (R : Prism S o) (a b : ℝ) (u v : S) : ℝ :=
  rk (R.strip a b u ⊓ R.strip a b v) - rk (R.strip a b (u ⊓ v))

class BridgeResults : Prop where
  paid {S X : Type} [CompleteLattice S] [Ranked S] [CutOK S]
      [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
      (R : Prism S o) {F G : Score S} {α err : ℝ} {x y : X}
      (hF : F.L2) (hG : G.L2) (hα : 0 < α)
      (hx : R.Sends (F.scale α) x) (hy : R.Sends (G.scale α) y)
      (hg : gap y x ≤ α * err) :
    PaidBy (prismBonus R) α err F G

end OAI.NumberTheory.Langlands.Search
