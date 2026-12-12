module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Analysis.Analytic.Basic

/-!
# Arithmetic returns interface

Marked disks joined by a marked path. The returns assertion
concerns one such disk, and controls the cost of a returned point
on a fixed spreading (here another base along with some coordinates).

For §4 of *Arithmetic estimates* and related applications.
Credits as in ReturnBounds.Window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems

/-- A disk mapping to Z, with marking. -/
structure Port (Z : Hall) (σ : Type) [Fintype σ] where
  center : σ → ℂ
  r : ℝ
  pos : 0 < r
  mark : (σ → ℂ) → Z.Mark
  continuous : ContinuousOn mark (Metric.ball center r)
  holo (f : Z.A) : AnalyticOnNhd ℂ (fun z => Z.loc (mark z) f) (Metric.ball center r)

structure Link (Z : Hall) (σ : Type) [Fintype σ] where
  fine : Port Z σ
  coarse : Port Z σ
  path : Path (fine.mark fine.center) (coarse.mark coarse.center)

variable {Z H : Hall} {σ τ : Type} [Fintype σ]

abbrev Port.disk (P : Port Z σ) := Metric.ball P.center P.r

structure Link.In (L : Link Z σ) (pass : Pass Z H) (V : Set H.Mark) : Prop where
  fine : Set.MapsTo (pass.lift ∘ L.fine.mark) L.fine.disk V
  coarse : Set.MapsTo (pass.lift ∘ L.coarse.mark) L.coarse.disk V
  path (t) : pass.lift (L.path t) ∈ V

/-- One sampled closed point on an affine cover of Z. -/
structure Catch (Z : Hall) (T : Type) [CommRing T] [Algebra Z.A T] where
  D : IntermediateField ℚ ℂ
  [finite : FiniteDimensional ℚ D]
  point : T →+* D
  onto : Function.Surjective point
  le : Z.E ≤ D
  constant (c : Z.E) :
    point (algebraMap Z.A T (algebraMap Z.E Z.A c)) = IntermediateField.inclusion le c
  δ : ℝ
  pos : 0 < δ
  le_one : δ ≤ 1

attribute [instance] Catch.finite

variable {T : Type} [CommRing T] [Algebra Z.A T]

/-- Packet of embeddings into the prescribed lift. -/
def Catch.packet (c : Catch Z T) (disk : Set (σ → ℂ))
    (v : (σ → ℂ) → T →+* ℂ) : Set (c.D →+* ℂ) :=
  {φ | (∀ e : Z.E, φ (IntermediateField.inclusion c.le e) = e) ∧
    ∃ z ∈ disk, φ.comp c.point = v z}

def Catch.Returns (c : Catch Z T) (disk : Set (σ → ℂ)) (f : (σ → ℂ) → Z.Pt) : Prop :=
  ∀ v : (σ → ℂ) → T →+* ℂ,
    (∀ t, ContinuousOn (fun z => v z t) disk) →
    (∀ z ∈ disk, ∀ a, v z (algebraMap Z.A T a) = f z a) →
    c.δ ≤ ((c.packet disk v).ncard : ℝ) / Module.finrank ℚ c.D

variable [Fintype τ]

/-- Absolute logarithmic height on the specified coordinates,
including a leading 1 as usual. -/
def Catch.ht (c : Catch Z T) (g : τ → Z.A) : ℝ :=
  Arith.affineHeight (fun i => (c.point (algebraMap Z.A T (g i)) : ℂ))

/-- Returns assertion at one scale. -/
def Offers (Z : Hall) (disk : Set (σ → ℂ)) (f : (σ → ℂ) → Z.Pt)
    (g : τ → Z.A) (cost : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra Z.A T] [Module.Finite Z.A T]
    [Algebra.Etale Z.A T] [IsDomain T],
    ∃ c : Catch Z T, c.Returns disk f ∧ cost (Module.finrank Z.A T) (c.ht g) c.δ

abbrev Port.Offers (P : Port Z σ) (pass : Pass Z H) (gen : τ → H.A)
    (cost : ℕ → ℝ → ℝ → Prop) : Prop :=
  ReturnBounds.Offers Z P.disk (Z.loc ∘ P.mark) (pass.ψ ∘ gen) cost

def FineCost (k α : ℝ) (d : ℕ) (h δ : ℝ) : Prop :=
  (1 + h + Real.log k) / δ ≤ d * k ^ α

def CoarseCost (L : ℝ) (d : ℕ) (h δ : ℝ) : Prop :=
  1 + h ≤ L ∧ 1 / δ ≤ d * L

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
