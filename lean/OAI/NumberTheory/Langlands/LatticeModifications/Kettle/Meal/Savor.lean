module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print

/-!
Schedulable reads and awards produced by cooking.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

namespace Meal
variable {h : L.Fit} {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
  {hh : (1 : ℕ∞) ≤ O.level} {I : Type} {b : I → Wall.Badge h.shape (l.roster Unit).home}
  {K : Type} [Fintype K] [Fintype I]

variable {s : Spark l} {m : ℕ} {X : (s.diadem h m).A.Rig} {d : fan.Dial}

attribute [local instance_reducible] Spark.diadem

def print {R : Roster} {S : Shape R} {O : Layer S} (Y : Farm O)
    (p : Snack K → VDivR Y.param) : Y.Print K :=
  ⟨p none, tip p⟩

def Savor (M : Meal w hh b K) (d : fan.Dial) (c : ℝ) (X : (s.diadem h m).A.Rig)
    (C : X.farm.Crop) : Prop :=
  ∃ p : Snack K → VDivR X.farm.param,
    (∀ (x : (Scene.residual h.shape.duo l.field).Strings) (z) (a),
      X.M.read X.r s.t x z (p a) =
        table (S := h.shape) (F := l.field) (D := l.setting (Bool × Unit)) M.g x z a) ∧
    ∀ u, h.shape.duo.ValidWidth (u - c • h.shape.duo.principal) →
      (print X.farm p).Valid M.m.κ (X.farm.hrz u)
        ((M.H / s.v) • VDivR.scalar _) ∧
      (print X.farm p).Award M.m.κ C (X.farm.hrz u) (M.target d)

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
