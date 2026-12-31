module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.AG.HeightModel

/-!
# Interface for building a model from a height

On a layer give a list height. We test invariance under reframing
at points valued in the actual field, over a **single** nonzero small
parameter value. This should give a model representing the height,
compatibly with all tests. From K-tests, finite exponent loss for Lift
on a nudge; we only ask for some margin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {O : Layer S} {T : Trait S}

namespace Model
variable (M : Model O T)

/-- Relative polarization, up to negative sign. -/
def Yielding (d : VDivR M.farm.param) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ L : VLine M.farm.param,
    n • (-d) = RealCoeff.of L.div ∧ RelAmple M.map L.line.val

/-- Representation of a height on the layer. -/
def Captures (h : VHeight (O.param T)) (d : VDivR M.farm.param) : Prop :=
  VHeight.ofDivR M.farm.param d = VHeight.pull (t := M.farm.param)
    (f := M.map) (fun _ _ h => h) h

lemma yielding_iff (d) :
    M.Yielding d ↔
      ∃ n : ℕ, 0 < n ∧ ∃ L : VLine M.farm.param,
        n • (-d) = RealCoeff.of L.div ∧ RelAmple M.map L.line.val := Iff.rfl

lemma Yielding.rational {M : Model O T} {d} (h : M.Yielding d) :
    RealCoeff.Rational d := by
  obtain ⟨n, hn, L, e, -⟩ := h
  rw [← neg_neg d]
  exact RealCoeff.Rational.neg ⟨n,hn,_,e⟩

end Model

def FieldOver.naturalEnv {G : Ground} (F : FieldOver G) : ValEnv G.k :=
  F.valEnv (show 0 < (1 : ℝ) from zero_lt_one)

namespace Layer

/-- Cost-invariance test. -/
def AtNudge (t : unitBall F.K) (h : VHeight (O.param T)) (N : Precision S) (m : ℕ) : Prop :=
  ∀ (x : O.space F.ring), (O.param T).val x = (t : F.ring) →
    ∀ e (a : S.Actor O.level F.ring)
      (ha : a.Fits (T.nudge N m (O.t.app x) e)) h₁ h₂,
    h F.naturalEnv ⟨O.lift _ a x ha (T.allowed_nudge _ _ _ _), h₁⟩ =
      h F.naturalEnv ⟨x, h₂⟩

end Layer

class BuildAPI (R : Roster) : Prop where
  build {S : Shape R} {O : Layer S} {T : Trait S}
    {F : FieldOver R.toGround} {t : unitBall F.K} {h : VHeight (O.param T)}
    {N : Precision S} {m : ℕ}
    (v : O.Valid) (hv : h.Verdant) (h₀ : t ≠ 0) (h₁ : ‖t‖ < 1)
    (inv : Layer.AtNudge t h N m) :
    ∃ M : Model O T, M.Nice ∧ M.Loose N ∧ ∃ d, M.Captures h d ∧ M.Yielding d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
