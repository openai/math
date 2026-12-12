module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Set Filter StateSpace Matrix
open scoped UpperHalfPlane MatrixGroups

namespace CuspComparison

/-- Orbit at `τ` of a one-complex-wire activation. -/
def eclipse [Digit] {A : Arena} {t : Therm} (a : ComplexState A t Unit) (τ : ℍ) :
    ComplexState A t Unit :=
  a.act (scene Unit τ.toSL2R)

/-- Frame condition in real label coordinates. -/
def QueryRotation (τ : ℍ) (g : Matrix Duo Duo ℝ) : Prop :=
  g.det = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, pairQ τ (g *ᵥ x) = c * plusQ x

/-- Real matrix acting by a rotation in the plane. -/
def Whirl (g : Matrix Duo Duo ℝ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, plusQ (g *ᵥ x) = c * plusQ x

class QueryActionLaws : Prop where
  moves (γ : SL(2,ℝ)) (τ : ℍ) (x) :
    pairQ (γ • τ : ℍ) (scene Unit γ *ᵥ x) =
    pairQ τ x / UpperHalfPlane.denom γ τ
  standard (τ : ℍ) : QueryRotation τ (scene Unit τ.toSL2R)
  freedom (τ : ℍ) (g) :
    QueryRotation τ g ↔ ∃ s, Whirl s ∧ g = scene Unit τ.toSL2R * s
  orbit [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {a : ComplexState A t Unit} (ha : a.Maxwell) :
    eclipse a UpperHalfPlane.I = a ∧
    Balanced (eclipse a) ∧
    (∀ τ g, QueryRotation τ g → eclipse a τ = a.act g) ∧
    ∀ s, Whirl s → a.act s = a

/--
Unfiltered family of thermal systems, for either radix.
See also `ThermalSequence`, specialized to ultrafilter batches.
-/
structure ThetaSystems [Digit] [OperatorBounds] (α : Type) where
  chosen : Digit.val = 2 ∨ Digit.val = 5
  fuel : α → ThermalInput
  policy (i) : (fuel i).Policy
  matchedTemperature (i) : (fuel i).MatchedTemperature
  flagTemplateLaws (i) : Fact (FlagTests.FlagTemplateLaws (fuel i).C)

attribute [instance] ThetaSystems.policy ThetaSystems.matchedTemperature ThetaSystems.flagTemplateLaws

variable [Digit]

abbrev ThetaSystems.k [OperatorBounds] {α : Type} (s : ThetaSystems α) (i : α) : ℝ := (s.fuel i).k

abbrev ThetaSystems.A [OriginalSpaceLaws] {α : Type} (s : ThetaSystems α) (i : α) : Arena := (s.fuel i).A

/-- Tensor powers of the orbit. -/
def constellation {A : Arena} {t : Therm} (ι : Type) [Finite ι]
    (a : ComplexState A t Unit) (τ : ℍ) : ComplexState A t ι :=
  cfamily (fun _ => eclipse a τ)

abbrev bandRep (A : Arena) (R : LevelThreeModel) (ι : Type) [Finite ι] (n : ℕ) :=
  A.monodromy ((R.mon_rep ι).labels (.radius n))

section
variable (R : LevelThreeModel) (hc : Coast R.g R.p)

/-- A finite-monodromy comparison field at one thermal index and one band.
Target may change from the arena on this band by equivariant W-isometric embedding.
-/
structure JointEstimates (A : Arena) (ι : Type) [Finite ι] (n : ℕ) where
  X : Type 1
  [metric : MetricSpace X]
  [complete : CompleteSpace X]
  [space : Space X]
  [w : WSpace X]
  [disk : DiskSpace X]
  [pure : PureSpace X]
  [pointed : Nonempty X]
  enter : A (box (ι × Bool) n) → X
  iso : Isometry enter
  wet : WMap enter
  mon : deck R.p →* (X ≃ᵢ X)
  intertwine (γ) (x) : enter (bandRep A R ι n γ x) = mon γ (enter x)
  field : ℍ → X
  tame : (Expo.shore R.g hc).Tame mon field

attribute [instance] JointEstimates.metric JointEstimates.complete JointEstimates.space JointEstimates.w
  JointEstimates.disk JointEstimates.pure JointEstimates.pointed

variable {R} {hc}

abbrev JointEstimates.cost {A : Arena} {ι : Type} [Finite ι] {n} (P : JointEstimates R hc A ι n) : ℝ :=
  (Expo.shore R.g hc).cash P.field

end

/-- Cheap bands: sufficiently large thermal index, then
sufficiently wide band. Squared distances unscaled. -/
def CompatibleActivation {α : Type} {A : α → Arena} (l : Filter α) (k : α → ℝ)
    (a : ∀ i, ComplexState (A i) .unit Unit) : Prop :=
  ∀ (R : LevelThreeModel) (hc : Coast R.g R.p) (ι : Type) [Finite ι] [Nonempty ι],
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set ℍ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ᶠ n in atTop,
        ∃ P : JointEstimates R hc (A i) ι n, P.cost ≤ C / k i ∧
          ∀ τ ∈ K, dist (P.enter ((constellation ι (a i) τ).rho n)) (P.field τ) ^ 2
            ≤ ε * Real.log (k i)

/-- Theta comparison input across all thermal parameters. -/
class Dawn : Prop where
  rehearsed [Digit] [OriginalSpaceLaws] {α : Type} (s : ThetaSystems α) (l : Filter α)
      (m : ∀ i, Meter (s.A i)) (v) :
    AsymptoticMeasurements l s.k m → ControlledSeed l s.k m .unit plusQ v →
    CompatibleActivation l s.k (fun i => complexMaxwell .unit (v i))

end CuspComparison

namespace ThermalSequence

variable [Digit] [OperatorBounds] {α : Type}

def sortie (W : ThermalSequence α) : CuspComparison.ThetaSystems α where
  chosen := W.chosen
  fuel := W.fuel
  policy := W.policy
  matchedTemperature := W.matchedTemperature
  flagTemplateLaws := W.flagTemplateLaws

end ThermalSequence

end OAI.NumberTheory.Transcendence.PeriodBounds
