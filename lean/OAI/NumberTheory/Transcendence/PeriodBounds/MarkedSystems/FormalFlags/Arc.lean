module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.PointedArc
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Flags on an arc

Syntax for horizontal transport (L19535). A formal arc on a smooth neighborhood
`J` is given by its pullback `r` to power series, used in `Panel.ArcFlag`.
We apply this both on a sprig and in parameter patches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open scoped PowerSeries LaurentSeries
open FormalFlags Function

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}

variable {n : Type} [DecidableEq n] [Fintype n] {H J : Hall} {D : Desk K}

namespace Panel

/-- Syntax for the algebraic Hodge filtration at any point. We will
use this only for sound systems, where each choice of projectors
gives the same subspaces. -/
def dFlag {R : Type} [CommRing R] (X : Panel p J n) (x : J.A →+* R) : ModuleFlag R n :=
  fun i => ((Classical.epsilon (X.Projector i)).map x).mulVecLin.range

/-- Normalized formal transport, in the direction from the moving point to the center. -/
structure Roll {R : Type} [CommRing R] [Algebra ℚ R] (X : Panel p J n) (r : J.A →+* R⟦X⟧)
    (T : Matrix n n R⟦X⟧) : Prop where
  init : T.map PowerSeries.constantCoeff = 1
  ode : T.map (PowerSeries.derivative (R := R)) =
    T * X.matrix r ((PowerSeries.derivative (R := R)).restrictScalars ℚ)

/-- Flag transported from the moving Hodge filtration along `r` and extended
to Laurent series. -/
def ArcFlag (X : Panel p J n) (r : J.A →+* K⟦X⟧) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  let e := algebraMap K⟦X⟧ K⸨X⸩
  ∃ T, X.Roll r T ∧ F = (X.dFlag (e.comp r)).map (T.map e)

end Panel

/-- Evaluation from an étale neighborhood along the parameter `X`. -/
structure PointedArc.Formal (S : PointedArc D) (r : S.J.A →+* K⟦X⟧) : Prop where
  init : PowerSeries.constantCoeff.comp r = D.val.comp S.sect.ψ
  base : r.comp S.base.ψ = PowerSeries.C.comp D.val
  tip : r S.tip = PowerSeries.X

def PointedArc.HasArcFlag (S : PointedArc D) (X : Panel p S.J n) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  ∃ r, S.Formal r ∧ X.ArcFlag r F

variable {σ : Type} {f : Hom J H}

/-- Evaluation in a patch along a polynomial arc `a`.
Polynomials give the displacement, with zero constant coefficient. -/
structure Patch.Formal (B : Patch σ f) (g : Pass D J) (a : σ → Polynomial K)
    (r : J.A →+* K⟦X⟧) : Prop where
  init : PowerSeries.constantCoeff.comp r = D.val.comp g.ψ
  base : r.comp f.ψ = PowerSeries.C.comp ((D.val.comp g.ψ).comp f.ψ)
  coord (i : σ) : r (B.coord i) = PowerSeries.C (D.val (g.ψ (B.coord i))) + ↑(a i)

def Patch.HasArcFlag (B : Patch σ f) (g : Pass D J) (X : Panel p J n)
    (a : σ → Polynomial K) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  ∃ r, B.Formal g a r ∧ X.ArcFlag r F

def ray (b : σ → ℚ) : σ → Polynomial K :=
  fun i => Polynomial.C (algebraMap ℚ K (b i)) * Polynomial.X

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
