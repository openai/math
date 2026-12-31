module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Well.PressureBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
# Recording deep bumps

Unary height for one pose trace. Importantly, a deep reading need
not be available as a vertical on the *original* wall: one passes to
higher parameters on a classical spring, increasing trait precision.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Filter

variable {R : Roster} {S : Shape R}

namespace Ordnance
variable (A : Ordnance S) {F : FieldOver R.toGround} {C : Scene S F}

/-- Sufficiently accurate. -/
def Focus (M : ℝ) : Prop :=
  ∀ i (n : ℕ+), A.N i = some n → M < (n : ℕ) * A.depth

def Bump (t : unitBall F.K) (w : Well A.D C) : Prop :=
  ∃ (X : A.Rig) (d : VDivR X.farm.param), RealCoeff.Rational d ∧
    ∀ x i, X.M.read X.r t x i d = w.stoneHeight x i

end Ordnance
class DeepWellAPI (S : Shape R) : Prop where
  eventually {F : FieldOver R.toGround} {C : Scene S F}
      (s : F.Spring) {D : Setting R} {w : Well D C}
      (v : w.Valid) (hw : w.w = .const 1) :
    ∃ M : ℝ, ∀ᶠ i in atTop, ∀ A : Ordnance S,
      let B := {A with D := D}
      B.Active C (s.t i) → B.Focus M → B.Bump (s.t i) w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
