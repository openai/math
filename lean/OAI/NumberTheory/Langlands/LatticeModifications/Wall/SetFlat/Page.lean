module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartStage

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

variable (b : SetFlat S)

/-- Chart maps f → f' related by reframe, with any available
marks related by reframe + left mark shift j. -/
def Match (P : Prism R.k) (f f' : b.H ⟶ P.R) (j : R.JAll)
    (a : S.Actor ⊤ P.R) (ha : a.Fits 0) : Prop :=
  (S.atlas ⊤).map f' b.x = ha.act ((S.atlas ⊤).map f b.x) ∧
    ∀ i h h', (b.dye i).val f' h' =
      R.ratConst _ (j i) * ((b.dye i).val f h * (Actor.close i a)⁻¹)

/-- Chart sections for actual labels, with finite plaque dependence
and geometric overlap compatibility. -/
structure Reads (σ : D.D → r.Y b.H) : Prop where
  finite : (Set.range σ).Finite
  fibers y : σ ⁻¹' {y} ∈ D.plaques.large
  base d : r.base.app (σ d) = (S.forget le_top).app b.x
  overlap (P : Prism R.k) (f f' j a ha) : b.Match P f f' j a ha →
    ∀ d, r.Y.map f' (σ d) = r.act.act (Actor.lower le_top a)
      (r.Y.map f (σ (op j • d))) (ha.lower _)

def pattern (q : Scan D r) : D.D → r.Y b.H :=
  fun d => q.pick b.inspector (D.plaques.diagram d)

structure Book (D : Setting R) (r : Reed S) : Prop where
  inj : Function.Injective (b.pattern (D := D) (r := r))
  range (σ : D.D → r.Y b.H) : σ ∈ Set.range (b.pattern (D := D) (r := r)) ↔
    b.Reads (D := D) (r := r) σ

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
