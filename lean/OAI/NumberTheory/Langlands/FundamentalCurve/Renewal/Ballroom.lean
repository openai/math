module

public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.MeanRide

/-! # Setting for horizontal renewal calculations -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}

variable (m : PrimeMotion P G) (s : Scalar R) (c : Bool)

/-- Props used for renewal at a horizontal stage. -/
structure Ballroom : Prop where
  valid : s.Valid
  coherent : R.Coherent
  compatible : (m.horiz c).R.Compatible
  law : m.D.HeightLaw s c
  strong : (m.horiz c).realize.Strong
  /-- Absolute deviation under translation. -/
  dAbs (z : TimeGroup G) (X) (t) :
    ((m.D.translate c z).bundle X).dAbs (z.scale * t) = z.scale * X.dAbs t
  /-- Weights for normalizing families to rank one. -/
  weights (a : ℝ) (ha : 0 < a) : ∃ X : (m.horiz c).R.Bundle, X.Neutral ∧ X.rank = a

namespace Ballroom

variable {m s c}
variable (h : Ballroom m s c)
include h

local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c

theorem scalar : (σ).Valid := m.D.sub.scalar_valid h.valid c

theorem realize : (σ).Similarity s (H).realize.bundleT 1 :=
  m.D.sub.realize_similarity h.valid c

theorem translate (z) : (σ).Similarity σ (tr z).bundleT z.scale :=
  h.law.similarity z

variable {d : Type} [Fintype d]
variable {A : Diagram d (m.horiz c).R.B}

theorem ride (ha : (σ).Horizontal A) (z x) :
    mark (A.post (tr z).bundleAF) x = (V).ride z (mark A x) :=
  h.law.action ha x z

variable [Division.Laws] [PencilExtension.{0}]

theorem inner_mark (ha : (σ).Horizontal A) (x y) :
    ⟪mark A y, mark A x⟫_ℂ = ⟪(σ).vec A y, (σ).vec A x⟫_ℂ := by
  let := h.coherent
  let := h.compatible
  exact (m.D.sub.inner_hvec h.valid ha ha x y).trans
    (h.scalar.inner_vec ha ha x y).symm

theorem norm_mark (ha : (σ).Horizontal A) (x) :
    ‖mark A x‖ = ‖(σ).vec A x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, h.inner_mark ha, ← norm_eq_sqrt_re_inner]

end Ballroom
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
