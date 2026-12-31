module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Actual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Approved
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Restrict

/-!
# Calibration by lifting a square against a profile

The kernel comparison criterion over a common dense span.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] (U : Setup D P)

/-- Global lift predicate for (constant tensor square, profile). -/
def SquareLifts (x : Γₘ U.family.O) (p : P) : Prop :=
  ∃ y : Γₘ U.ds, ∀ X,
    U.ext.Lifted ((U.dec X).tsq fun _ => Square.sq ℝ (x.app X)) p (y.app X)

/-- The pairing intrinsically calibrates Hilbert vectors and degrees. -/
def Calibrated {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (forms : H →ₗ[ℂ] Γₘ U.family.O) (deg : P →ₗ[ℝ] ℝ) : Prop :=
  ∀ v p, U.SquareLifts (forms v) p ↔ ‖v‖ ^ 2 = deg p

variable {C E : Display k} {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
  (V : Setup E Q) (F : DisplayMap C D) (G : DisplayMap C E)
  (φ : P →ₗ[ℝ] Q)

/-- Comparison across a span. -/
structure Caliper : Prop where
  eq : U.family.restrict F = V.family.restrict G
  square (h : V.family.Mapping (U.family.restrict F) G) {u v p} :
    (U.family.mapping_restrict F).gpull u = h.gpull v →
    U.SquareLifts u p → V.SquareLifts v (φ p)

/-- With matching markings and comparable profiles we get a caliper. -/
class HaveCalipers (k : Type) [Field k] [Points k] : Prop where
  get {C D E : Display k} [IsSite C] [IsSite D] [IsSite E]
    {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
    {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
    {L : Orders D P} {L' : Orders E Q} {M : Markings D} {M' : Markings E}
    {F : DisplayMap C D} {G : DisplayMap C E} [IsDense F] [IsDense G]
    {φ : P →ₗ[ℝ] Q} {ψ : Q →ₗ[ℝ] P} (e : ℕ ≃ ℕ)
    (g : (L.setup M.approvals).Good) (g' : (L'.setup M'.approvals).Good)
    (a : (L.restrict F).Comparable (L'.restrict G) (.id C) φ)
    (b : (L'.restrict G).Comparable (L.restrict F) (.id C) ψ)
    (m : ∀ i, (M i).restrict F = (M' (e i)).restrict G) :
    (L.setup M.approvals).Caliper (L'.setup M'.approvals) F G φ

variable {U V F G φ} in
lemma Caliper.mapping (h : Caliper (k := k) U V F G φ) :
    V.family.Mapping (U.family.restrict F) G :=
  h.eq.symm ▸ V.family.mapping_restrict G

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
