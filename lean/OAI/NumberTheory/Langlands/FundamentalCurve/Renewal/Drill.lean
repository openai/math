module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.Vertical
public import OAI.NumberTheory.Langlands.ED.Score
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-! # Horizontal input sequences with central drift -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {s : Scalar R} {c : Bool}
variable {d : Type} [Fintype d]
local notation "H" => m.horiz c
local notation "V" => m.heightRep s c
variable {I : Type}

-- Central drift q denotes the correction; actual input marks follow q⁻¹.

/-- A sequence drilling at v, focused and with vectors converging up to q. -/
structure Drill (l : Filter I) (m : PrimeMotion P G) (s : Scalar R) (c : Bool)
    (v : (d → ℂ) →ₗ[ℂ] (m.heightRep s c)) (q : I → TimeGroup G)
    (A : I → Diagram d (m.horiz c).R.B) : Prop where
  central (i z) : Commute z (q i)
  horizontal (i) : (m.scalar s c).Horizontal (A i)
  peaks (W) : Peaks (R := (m.horiz c).R) l (fun i => A i W) (fun _ => score v W)
  marks (x) : Tendsto
    (fun i => (m.heightRep s c).ρ (q i) (m.D.sub.hvec s c (A i) x))
    l (𝓝 (v x))

/-- Raise from a drill. -/
def drillRaise (v : (d → ℂ) →ₗ[ℂ] V) (A : I → Diagram d (H).R.B) (w : Place R) :
    Raise I m c d :=
  ⟨fun i => (A i).graph, w, 0, score v⟩

/-- Drift frame. -/
def encoder (m : PrimeMotion P G) (s : Scalar R) (c : Bool) (z : TimeGroup G) :
    m.heightRep s c →ₗᵢ[ℂ] s.H where
  toLinearMap := (m.height s c).subtype.comp ((m.heightRep s c).ρ z⁻¹).toLinearMap
  norm_map' := m.unitary_heightRep s c z⁻¹

theorem encoder_one (x : V) : encoder m s c 1 x = x.val := by
  change ((V).ρ (1: TimeGroup G)⁻¹ x).val = _
  rw [inv_one, HilbRep.ρ_one]

theorem encoder_ρ (z) (x : V) : encoder m s c z ((V).ρ z x) = x.val :=
  congrArg Subtype.val ((V).ρ_inv_ρ z x)

variable {l : Filter I}
variable {v : (d → ℂ) →ₗ[ℂ] (m.heightRep s c)}
variable {q : I → TimeGroup G}
variable {A : I → Diagram d (m.horiz c).R.B}

theorem Drill.mono (h : Drill l m s c v q A) {l'} (e : l' ≤ l) : Drill l' m s c v q A :=
  ⟨h.central, h.horizontal, fun W => (h.peaks W).mono e, fun x => (h.marks x).mono_left e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
