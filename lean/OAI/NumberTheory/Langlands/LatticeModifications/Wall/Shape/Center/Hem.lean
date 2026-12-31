module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Graph
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Graph class consequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def yard : MvPolynomial S.Panel ℚ →ₗ[ℚ] A (pt R.k) :=
  (flatOp (toPt c.loft)).integral.comp (aeval c.panels).toLinearMap

def trimYard (z : c.Quill) : MvPolynomial S.Panel ℚ →ₗ[ℚ] A (pt R.k) :=
  (flatOp (toPt (c.trim z).C)).integral.comp
    ((A.pull (c.trim z).ι).comp (aeval c.panels)).toLinearMap

variable [CourtAPI] [MassAPI R.k] [FlatAPI R.k] {c} {z : c.Quill} {q : c.Ink}

lemma Spec.cancel (h : c.Spec z q) {x : A c.loft}
    (hx : (flatOp (toPt c.loft)).thenAs x (Category.id_comp _) =
      (flatOp (toPt (c.trim z).C)).post (c.trim z).ι rfl) :
    x = aeval c.panels (c.blended q) :=
  (c.profile.cast_panorama c.a R.k).bsmooth.strong.cancel (.id _) _ (hx.trans h.graph.symm)

variable [ProperCancel (Space R.k)]

lemma Spec.integral (h : c.Spec z q) (p) :
    c.yard (c.blended q * p) = c.trimYard z p := by
  let z' := c.trim z
  have d := c.profile.cast_panorama c.a R.k
  have pr : BProper z'.ι := BProper.of_comp z'.panorama.bproper d.bsmooth.rep
  change (flatOp (toPt c.loft)).integral (aeval c.panels _) =
    (flatOp (toPt z'.C)).integral (A.pull z'.ι (aeval c.panels p))
  rw [← Op.integral_post (flatOp (toPt z'.C)) d.bproper pr rfl, ← h.graph]
  rw [map_mul,mul_comm,Op.integral_def,A.mul_def,Op.integral_def,
    Op.assoc _ _ _ d.bsmooth.rep (.id _) (.id _) _ _ (Category.id_comp _) (Category.id_comp _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
