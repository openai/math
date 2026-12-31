module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber

/-! The constant-center draw. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

namespace Badge
variable (b : Badge S R.home) {A : R.Alg} {l : ℕ}

def plumb : R.meadow S.Rung ⟶ S.atlas ⊤ := riser b.data

lemma plumb_zero : b.plumb.app (Axle.zero S) = b.data := by
  change Matrices.map _ b.data * Matrices.map _ (rise 0) = (show S.Matrices _ from b.data)
  erw [rise_zero,map_one,mul_one]
  exact Eq.trans (congrArg (fun f => (S.atlas _).map f b.data) fromBase_baseAlg)
    ((S.atlas _).map_id _)

lemma plumb_low (z : R.meadow S.Rung A) (m : ℕ∞) :
    (S.forget le_top).app (b.plumb.app z) = (riser (b.low m)).app z := by
  change Matrices.map (JetRing.lower (le_top : m ≤ ⊤))
      (Matrices.map (R.jetMap ⊤ (fromBase A)) b.data * Matrices.map JetRing.of (rise z)) =
    Matrices.map (R.jetMap m (fromBase A)) (b.low m) * Matrices.map JetRing.of (rise z)
  erw [map_mul]
  exact congrArg₂ (· * ·) ((S.forget (le_top : m ≤ ⊤)).naturality (fromBase A) b.data) (congrArg
    (fun f => Matrices.map f (rise z)) (show (JetRing.lower le_top).comp JetRing.of = _ from
      RingHom.ext (JetRing.lower_of le_top)))

variable [NeZero l]

lemma plumb_of_wing (y : S.atlas l A) (h : (wing (b.low l)).app y = fun _ => 0) :
    (S.forget le_top).app (b.plumb.app ((rung (b.low l)).app y)) = y :=
  (b.plumb_low ..).trans (riser_of_wing _ _ h)

lemma center_rung (V : ValEnv R.k) (y : S.atlas l V.R)
    (h : V.center y = Axle.spot (b.low l)) :
    V.center ((rung (b.low l)).app y) = Axle.spot (Axle.zero S) := by
  rw [ValEnv.center]
  have : (rung (b.low l)).app (b.low l) = Axle.zero S :=
    (congrArg (rung _).app (riser_zero _).symm).trans (riser_rung _ _)
  rw [← this]
  change ptMap (rung _) (V.center y) = _
  rw [h]
  unfold Axle.spot
  rw [← bpt_comp, Category.assoc, ofPoint_comp]

end Badge

class PlumbAxleLaw (S : Shape R) : Prop where
  isolated (b : Badge S R.home) : Axle.Isolated b b.plumb

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
