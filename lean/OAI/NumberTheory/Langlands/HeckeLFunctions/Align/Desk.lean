module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Coupon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit

/-!
# A transfer desk
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
@[expose] public section

/-- Background, coupon market and normalized poses (including safe ones indexed by J). -/
structure Desk (L : T.Level) (ι J : Type) {n : ℕ} (K : Kit B.k) (_b : Bunch K.G.Z n)
    (P : Type) where
  back : Back L ι
  m : Market L J K.R P
  pose : ι → K.Pose n
  pick : J → ι

namespace Desk

variable (d : Desk L ι J K b P)

abbrev eval (i) := K.eval b (d.pose i)

abbrev weight (j) := K.weight (d.pose (d.pick j))

/-- Vector of all evaluations at normalized poses. -/
def evals : K.A b →ₐ[B.k] (ι → K.R) := AlgHom.pi d.eval

/-- Restrict operator families. -/
def cut (X : L.Spool) : Op ι X →ₐ[B.k] Op J X :=
  AlgHom.pi fun j => Pi.evalAlgHom _ _ (d.pick j)

/-- Chart realization of a field of actions. -/
structure Realizes (X : L.Spool) {C : Type} [CommRing C] [Algebra B.k C]
    (ρ : ι → C →ₐ[B.k] X.End) (f : X.End →ₐ[B.k] K.R) (a : C →ₐ[B.k] K.A b) : Prop where
  placed : f ∈ d.m.placed X
  eval (i c) : d.eval i (a c) = f (ρ i c)

structure Ready [AddCommMonoid P] [LE P] : Prop where
  back : d.back.Valid
  market : d.m.Valid
  cash {X x} : x ∈ d.back.alg X → d.cut X x ∈ d.m.cash X
  reflects {X f} : X.Pos → f ∈ d.m.placed X →
    ∀ x ∈ d.back.alg X, onOp f (d.cut X x) ∈ d.m.shown → onOp f x ∈ d.evals.range
  inj : Function.Injective d.evals

end Desk

/-- Evaluate unit field. -/
def unitAt {X : L.Spool} (u : (Op J X)ˣ) (j : J) : X.Endˣ :=
  Units.map (Pi.evalAlgHom B.k _ j).toMonoidHom u

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
