module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pauli
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detects

/-!
# Reduction of detection to unary and binary probes — interface

A probe extension may depend on the finite list of target vectors, the
pair of legs, even the target matrix element. For the binary probe it
suffices to show a lower bound for costs of ordinary lifts for a specific
rational tensor approximant (a signed sum of twice-squares), in a
possibly larger ring at a compatible or lower price.

This intermediate step of Paper 3 §14 keeps us in the physical
rather than measured setting,
and lets us amplify anew for each finite list and tolerance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms
open scoped ComplexConjugate InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}

/-- Extension with contracted price. -/
structure Test (a : Trop.Price k R) where
  S : CommAlgCat.{0} k
  good : Trop.ManyUnits k S
  b : Trop.Price k S
  inc : R ⟶ S
  cost {D} : 0 ≤ D → b (Trop.map inc.hom D) ≤ a D
  f : a.q.H →L[ℝ] b.q.H
  contract : ‖f‖ ≤ 1
  f_of (p) : f (a.q.of p) = b.q.of (Phi.map inc p)

/-- Signed sum: false side minus true side. -/
def cash {d : ℕ} {E : Type*} [AddCommGroup E] (f : Bool → Fin d → E) : E :=
  ∑ r, f false r - ∑ r, f true r

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {n : ℕ}

/-- Quaternionic mixed weight probe: matrix coefficient at u,v for 2(x+y)². -/
def cross (Q : QuatStr H) (u v x y : H) : ℝ :=
  (⟪x,u⟫_ℂ * conj ⟪y,v⟫_ℂ + Q.omega x u * conj (Q.omega y v)).re

/-- Probe value per slot. -/
def reading (c : Dial) (Q : QuatStr H) (u v x y : H) : ℝ :=
  (c.a : ℝ) * c.b * cross Q u v x y +
    ((c.b : ℝ)^2 - (c.a : ℝ)^2) / 4 * (‖x‖^2 * ‖v‖^2 - ‖u‖^2 * ‖y‖^2)

/-- Inertia budget below the slope threshold. -/
def Enough {d : ℕ} (B : ℕ) (z : Bool → Fin d → H) (u : H) : Prop :=
  ‖u‖ ^ 2 + ∑ s, ∑ r, ‖z s r‖ ^ 2 < 2 * (B : ℝ)^2

/-- Probe criterion for detection. -/
structure Probes (Q : QuatStr H) (a : Trop.Price k R)
    (j : Legs n H →L[ℝ] a.q.H) : Prop where
  single (i : Fin n) : ∃ e : Test a, ∀ z, ‖e.f (j z)‖ = ‖z i‖
  mixed (p : PairIdx n) {d} (z : Bool → Fin d → Legs n H)
      (B : ℕ) (hB : 0 < B)
      (c : Dial) (u v : H)
      (hu : Enough B (fun s r => z s r p.i) u)
      (hv : Enough B (fun s r => z s r p.j) v) (ε : ℝ) (he : 0 < ε) :
    ∃ (e : Test a) (x : Bool → Fin d → Phi e.S),
      (∀ σ r, ‖e.b.q.of (x σ r) - e.f (j (z σ r))‖ ≤ ε) ∧
      ∀ D, Phi.SquareLift (cash fun σ r => 2 • Square.sq ℚ (x σ r)) D →
        (cash fun σ r => reading c Q u v (z σ r p.i) (z σ r p.j)) ≤
          (B : ℝ) ^ 2 * e.b |D| + ε

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
