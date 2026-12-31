module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Incidence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import OAI.Optimization.Langlands.CellProfit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Geometry required at the destination (in the grade limit).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Optimization.Langlands

open Entangle MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {M : Type} [CompleteLattice M] [Ranked M]
variable {Ω : Type} [MeasurableSpace Ω]

/-- One edge after grading. The crossing T is interpreted as a relation
P → Y/J. Y need not be shared between edges. μ will be a finite measure,
h the income. -/
structure Landing (μ : Measure Ω) (h : Ω → Pay)
    (c : Chart M (Fin 2)) (R P J T Y : M) : Prop where
  le : J ≤ Y
  leR : Y ≤ R
  regY : c.reg Y
  regT : c.reg T
  leT : T ≤ P ⊔ Y
  right : T ⊓ R = J
  rkT : rk T = rk P + rk J
  rkY : rk Y = rk J + μ.real Set.univ
  ker : rk (T ⊓ P) = rk P - μ.real Set.univ
  sup_deg (U) : c.d U (P ⊔ Y) = c.d U P + c.d U Y
  crossing (U) : c.d U T = c.d U P + c.d U J
  strict (U) : c.d U (T ⊓ P) = c.d U T - c.d U Y
  total (U) : c.d U Y = c.d U J + ∫ ω, h ω U ∂μ

def Income (μ : Measure Ω) (h : Ω → Pay) (c : Chart M (Fin 2))
    {J Y : M} (le : J ≤ Y) : Prop :=
  ∀ U ∈ interior (tests (Fin 2)), ∀ t,
    cellProfit c.reg (c.d U) le t = ∫ ω, max (h ω U - t) 0 ∂μ

structure Landed (σ : Bool) (μ : Measure Ω) (h : Ω → Pay)
    (c : Chart M (Fin 2)) (b : Incidence M) : Prop where
  disjoint (j) : b.P j ⊓ b.R = ⊥
  regP (j) : c.reg (b.P j)
  regJ (k) : c.reg (b.J k)
  costP (j) : c.d (plus σ j) (b.P j) ≤ 0
  costJ (k) : c.d (minus σ k) (b.J k) ≤ 0
  edge {j k} : Edge j k →
    ∃ Y, ∃ l : Landing μ h c b.R (b.P j) (b.J k) (b.T j k) Y,
      (j = false → k = false → Income μ h c l.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
