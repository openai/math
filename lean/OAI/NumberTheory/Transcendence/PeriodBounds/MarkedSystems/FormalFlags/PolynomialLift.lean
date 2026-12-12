module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorSeparation

/-!
# Lifting polynomial arcs

Lift polynomial arcs through a chosen point, in an étale parameter
neighborhood. For *Arithmetic estimates* L19658–60 and L19531–33. See also Optics
and the claim about seeds for arcs in such patches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix
open scoped LaurentSeries PowerSeries

namespace Patch

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {σ : Type} {H J : Hall} {f : Hom J H}

/-- Lift of a polynomial arc to the parameter neighborhood J. Based
at the given point (as a map on markings), staying over the same point
of H, with the prescribed displacement in parameter coordinates. -/
structure Lifts (B : Patch σ f) (g : Pass D J) (a : σ → Polynomial K)
    {D' : Desk K} (h : D ≤ D') (S : PointedArc D') (u : Pass S.J J) : Prop where
  center : u.comp S.sect = g.comp (Desk.arrow h)
  fixed : u.ψ.comp f.ψ = S.base.ψ.comp ((g.comp (Desk.arrow h)).ψ.comp f.ψ)
  disp (i : σ) : ∃ b : Polynomial D'.A,
    b.map D'.val = a i ∧
    u.ψ (B.coord i) =
      S.base.ψ ((Desk.arrow h).ψ (g.ψ (B.coord i))) + b.eval₂ S.base.ψ S.tip

/-- Availability and formal computation of polynomial lifts;
includes the arc flag for a sound system on J. -/
structure Passage (B : Patch σ f) (g : Pass D J) : Prop where
  lift {a} : Starts a → ∃ (D' : Desk K) (h : D ≤ D') (S : PointedArc D') (u : Pass S.J J),
    B.Lifts g a h S u
  radial (b : σ → ℚ) : ∃ (S : PointedArc D) (u : Pass S.J J),
    B.Lifts g (ray b) le_rfl S u
  unique_formal {a} : Starts a → ∃! r, B.Formal g a r
  formal {a} {D' : Desk K} {h : D ≤ D'} {S : PointedArc D'} {u : Pass S.J J} {r} :
    B.Lifts g a h S u → S.Formal r → B.Formal g a (r.comp u.ψ)
  unique_flag {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 J n} {a} :
    Starts a → X.Sound → ∃! F, B.HasArcFlag g X a F
  flag {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 J n} {a}
      {D' : Desk K} {h : D ≤ D'} {S : PointedArc D'} {u : Pass S.J J} :
    Starts a → X.Sound → B.Lifts g a h S u →
    ∀ F, B.HasArcFlag g X a F ↔ S.HasArcFlag (X.pull u) F

end Patch

class Ferry : Prop where
  passage {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K} {σ : Type} [Finite σ]
      {H J : Hall} {f : Hom J H} (B : Patch σ f) (g : Pass D J) :
    B.Passage g

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
