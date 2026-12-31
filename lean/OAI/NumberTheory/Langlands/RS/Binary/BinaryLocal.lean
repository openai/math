module

public import OAI.NumberTheory.Langlands.RSGeneric
public import OAI.NumberTheory.Langlands.RS.SphericalPacket
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.Targets
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import Mathlib.Order.Filter.Cocardinal

/-! Local binary packets: intermediate goals for padding. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RS.Binary

open Filter

def left (b : ℕ) (z : ℝ) : ℂ := -z + b / 2
def right (a : ℕ) : ℂ := -(a : ℂ) / 2

variable {a b n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

def binaryGamma (π : HilbDual (MGL n K)) (τ : HilbDual (MGL a K))
    (σ : HilbDual (MGL b K)) (z : ℝ) : MerUnits :=
  (pairGamma π τ).translate (left b z) * (pairGamma π σ).translate (right a)

def binaryL [IsUltrametricDist K]
    (π : HilbDual (MGL n K)) (τ : HilbDual (MGL a K))
    (σ : HilbDual (MGL b K)) (z : ℝ) : MerUnits :=
  (FiniteRS.pairL π.toIrr τ.toIrr).translate (left b z) *
    (FiniteRS.pairL π.toIrr σ.toIrr).translate (right a)

def shiftedSatake [IsUltrametricDist K] (π : HilbDual (MGL a K)) (s : ℂ) : Multiset ℂ :=
  π.satake.map ((resCard K : ℂ) ^ (-s) * ·)

variable [MeasurableSpace K] [BorelSpace K]

structure Partner (A : Fiber (MGL (a+b) K)) (z : ℝ)
    (P : Fiber (MGL a K)) (Q : Fiber (MGL b K)) (t : Target P.V Q.V)
    (d : Balanced) (X : Fiber (MGL (d.rank (a+b)) K)) (M γ : MerUnits) : Prop where
  eval : Evaluates P Q t z A
  unique (ψ : AddCharacter K) : ψ ≠ 1 → A.WhUnique ψ
  test : PairTest d (stdCharacter K) X A M γ

variable (K)

def ArchPacket [IsArch K] : Prop :=
  ∀ (d : Balanced) (a b : ℕ) [NeZero a] [NeZero b]
    (π : HilbDual (MGL (d.rank (a+b)) K)) (τ : HilbDual (MGL a K))
    (σ : HilbDual (MGL b K)) (z), ∃ A,
      Partner A z τ.rep.archFiber σ.rep.archFiber (archTarget τ.rep σ.rep)
        d π.rep.archFiber 1 (binaryGamma π τ σ z)

def NonarchPacket [IsUltrametricDist K] : Prop :=
  ∀ (d : Balanced) (a b : ℕ) [NeZero a] [NeZero b]
    (π : HilbDual (MGL (d.rank (a+b)) K)) (τ : HilbDual (MGL a K))
    (σ : HilbDual (MGL b K)), π.Generic → τ.Generic → σ.Generic →
    ∀ᶠ z : ℝ in cocountable, ∃ A,
      Partner A z τ.rep.sm.fiber σ.rep.sm.fiber (algTarget ..)
        d π.rep.sm.fiber (binaryL π τ σ z) (binaryGamma π τ σ z) ∧
      (τ.Spherical → σ.Spherical →
        A.HasEigen (shiftedSatake τ (left b z) + shiftedSatake σ (right a)))

end OAI.NumberTheory.Langlands.RS.Binary
