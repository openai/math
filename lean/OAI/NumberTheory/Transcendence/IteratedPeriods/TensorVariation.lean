module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ArithmeticLineVariation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift

/-!
# Tensor products of variations along a slice

Each primitive factor is evaluated along a line from its marked point. The
étale action is taken at the marked point, and the Hodge action varies along
the slice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups OAI.Analysis.Nash

variable {ι : Type} [Fintype ι]

/-- A nonempty tensor product of arithmetic variations on punctured lines. -/
inductive TensorVariation (x : ι → ℂ) : (n : Type) → [DecidableEq n] → [Fintype n] → Type 1
  | prim {B : PuncturedLineFamily x} {n : Type} [DecidableEq n] [Fintype n]
      (S : ArithmeticLineVariation B n) (a : (ι → ℂ) → ℂ) (ha : NashAt x a) :
      TensorVariation x n
  | tensor {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      (l : TensorVariation x m) (r : TensorVariation x n) :
      TensorVariation x (m × n)

namespace TensorVariation

variable {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]

def weight (b : TensorVariation x n) : n → ℕ :=
  b.rec (motive := fun n _ _ _ => n → ℕ)
    (fun S _ _ => S.wt)
    (fun _ _ u v i => u i.1 + v i.2)

def etaleAction (b : TensorVariation x n) (y : ι → ℂ) (σ : GalC) : GL n ℤ_[2] :=
  b.rec (motive := fun n _ _ _ => GL n ℤ_[2])
    (fun S _ _ => S.deck y σ)
    (fun _ _ d e => glTens (d, e))

def hodgeAction (b : TensorVariation x n) (y : ι → ℂ) (t : ℂ) (z : HT) : GL n ℂ :=
  b.rec (motive := fun n _ _ _ => GL n ℂ)
    (fun S a _ => S.hod y (Path.segment 0 (t * a y)).toContinuousMap z)
    (fun _ _ d e => glTens (d, e))

def auxiliaryFunctions (b : TensorVariation x n) : Set ((ι → ℂ) → ℂ) :=
  b.rec (motive := fun _ _ _ _ => Set ((ι → ℂ) → ℂ))
    (fun S a _ => insert a S.aux)
    (fun _ _ A B => A ∪ B)

/-- Every primitive factor admits the corresponding polarized lift. -/
def HasPolarizedLifts (b : TensorVariation x n) : Prop :=
  b.rec (motive := fun _ _ _ _ => Prop)
    (fun S _ _ => S.toPuncturedLineVariation.HasPolarizedLift)
    (fun _ _ => And)

theorem prim_hasPolarizedLifts {B : PuncturedLineFamily x} (S : ArithmeticLineVariation B n)
    {a : (ι → ℂ) → ℂ} (ha : NashAt x a) :
    (prim S a ha).HasPolarizedLifts ↔ S.toPuncturedLineVariation.HasPolarizedLift :=
  Iff.rfl

variable {m : Type} [DecidableEq m] [Fintype m]

theorem tensor_hasPolarizedLifts (b : TensorVariation x m) (c : TensorVariation x n) :
    (b.tensor c).HasPolarizedLifts ↔ b.HasPolarizedLifts ∧ c.HasPolarizedLifts :=
  Iff.rfl

theorem HasPolarizedLifts.prim {B : PuncturedLineFamily x} {S : ArithmeticLineVariation B n}
    {a : (ι → ℂ) → ℂ} {ha : NashAt x a} (h : S.toPuncturedLineVariation.HasPolarizedLift) :
    (TensorVariation.prim S a ha).HasPolarizedLifts :=
  h

theorem HasPolarizedLifts.tensor {b : TensorVariation x m} {c : TensorVariation x n}
    (hb : b.HasPolarizedLifts) (hc : c.HasPolarizedLifts) : (b.tensor c).HasPolarizedLifts :=
  ⟨hb, hc⟩

end TensorVariation

end OAI.NumberTheory.Transcendence.IteratedPeriods
