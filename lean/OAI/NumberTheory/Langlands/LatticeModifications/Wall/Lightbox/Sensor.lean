module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Pack

/-!
# Recover the bundle entries by complementary powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ} {X : Space R.k}

/-- Complementary power. -/
def Ray.mirror (e : Ray S i) : A S.auxiliary :=
  S.trimPower i (fun u => (S.profile i).dim u - e.exp u)

/-- Form the bundle for the push to Packet, by cutting and pushing to the bounded piece. -/
def imageBundle (b : X ⟶ bounded R.p R.k R.σ (S.profile i).word a)
    (q : X ⟶ S.auxiliary) (x : Op X.toPt) : Bundle S i a :=
  fun e => (Op.capOut (A.pull q e.mirror) _ x).post b rfl

variable (R) in
class Sensor : Prop where
  assembles [Subsingleton R.I] {S : Shape R} {i : R.I} {a : ℕ} {X : Space R.k}
    (b : X ⟶ bounded R.p R.k R.σ (S.profile i).word a)
    (q : X ⟶ S.auxiliary) (proper : BProper (prod.lift b q)) (x : Op X.toPt) :
    assemble (imageBundle b q x) = x.post (prod.lift b q) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
