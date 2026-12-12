module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc

/-!
# Lifting arcs; changing frames

*Arithmetic estimates* L19532–40. Lift any algebraic coordinate arc as given after spreading.
Also record that our arc flags in frames respect changes by compatible
isomorphisms — so consistent with reading them intrinsically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix
open scoped PowerSeries LaurentSeries

/-- Lifting in a patch: any displacement arc through zero yields (on
an étale refinement of the arc) a map through the given point with
the specified displacement of the parameters. Cf. Ferry for polynomial
displacements specified over K. -/
def Harbor : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [IsAlgClosed K]
    (D : Desk K) (σ : Type) [Finite σ]
    (H J : Hall) (f : Hom J H) (B : Patch σ f) (g : Pass D J)
    (S : PointedArc D) (a : σ → S.J.A), (∀ i, S.sect.ψ (a i) = 0) →
    ∃ (T : PointedArc D) (b : S.Amplifies T (Desk.arrow le_rfl)) (u : Pass T.J J),
      u.comp T.sect = g ∧
      u.ψ.comp f.ψ = T.base.ψ.comp (g.ψ.comp f.ψ) ∧
      ∀ i, u.ψ (B.coord i) = T.base.ψ (g.ψ (B.coord i)) + b.g.ψ (a i)

/-- For transport along an arc, compatible isomorphisms carry the flags
by their matrix at the center, and intertwine the transports. -/
def FourierArray : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [IsAlgClosed K] (D : Desk K)
    (m n : Type) [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (S : PointedArc D) (X : Panel 2 S.J m) (Y : Panel 2 S.J n)
    (f : X.Map Y),
    X.Sound → Y.Sound → f.Mono → f.Epi →
    let M := f.dR.map (D.val.comp S.sect.ψ)
    (∀ r T U, S.Formal r → X.Roll r T → Y.Roll r U →
      M.map PowerSeries.C * T = U * f.dR.map r) ∧
    ∀ F G, S.HasArcFlag X F → S.HasArcFlag Y G →
      F.integral.map (M.map PowerSeries.C) = G.integral ∧ F.map (castL M) = G

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
