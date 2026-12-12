module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ArcMotion
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Formal horizontal transport of flags

For *Arithmetic estimates* L19535–41. Transport on the formal arc over K. Taylor identification,
including connection compatibility; flags at both the power and Laurent levels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix
open scoped LaurentSeries PowerSeries

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {J : Hall}
  {n : Type} [DecidableEq n] [Fintype n]

/-- Transport T back to the center: compatibility and Griffiths for a direction d.
`A` specifies the connection matrix at the center for that direction. -/
structure Panel.Carries {R : Type} [CommRing R] [Algebra ℚ R]
    (X : Panel 2 J n) (r : J.A →+* R)
    (T : Matrix n n R) (F : ModuleFlag R n) (d : Derivation ℚ R R) (A : Matrix n n R) : Prop where
  compat : T.map d + A * T = T * X.matrix r d
  griff (j) (v : n → R) : v ∈ F j → d ∘ v + A *ᵥ v ∈ F (j - 1)

namespace PointedArc

/-- Properties over K for a fixed sprig, transport and flag. -/
structure Stable (S : PointedArc D) (X : Panel 2 S.J n)
    (r : S.J.A →+* K⟦X⟧) (T : Matrix n n K⟦X⟧) (F : ModuleFlag K⸨X⸩ n) : Prop where
  unit : IsUnit T
  from_arc : F.integral = (X.dFlag r).map T
  extend (j) : F j = Submodule.span K⸨X⸩ (latticeCoord '' (F.integral j))
  sp : F.sp = (X.pull S.sect).dFlag D.val
  good : F.Good
  good_int : F.integral.Good
  dsA : X.Carries r T F.integral ((PowerSeries.derivative (R := K)).restrictScalars ℚ) 0
  dsL (δ : Derivation ℚ K⸨X⸩ K⸨X⸩)
      (h : ∀ u : K⟦X⟧, δ ↑u = ↑(PowerSeries.derivative (R := K) u)) :
    X.Carries ((algebraMap _ _).comp r) (T.map (algebraMap _ _)) F δ 0
  baseA (d : Derivation ℚ K K) (δ : Derivation ℚ K⟦X⟧ K⟦X⟧)
      (h : ∀ u j, PowerSeries.coeff j (δ u) = d (PowerSeries.coeff j u)) :
    X.Carries r T F.integral δ (((X.pull S.sect).matrix D.val d).map PowerSeries.C)
  baseL (d : Derivation ℚ K K)
      (δ : Derivation ℚ K⟦X⟧ K⟦X⟧) (ε : Derivation ℚ K⸨X⸩ K⸨X⸩)
      (h : ∀ u j, PowerSeries.coeff j (δ u) = d (PowerSeries.coeff j u))
      (g : ∀ u : K⟦X⟧, ε ↑u = ↑(δ u)) :
    X.Carries ((algebraMap _ _).comp r) (T.map (algebraMap _ _)) F ε
      (castL ((X.pull S.sect).matrix D.val d))

/-- The analytic function has the indicated expansion. -/
def Reads (f : ℂ → ℂ) (u : K⟦X⟧) : Prop :=
  AnalyticAt ℂ f 0 ∧ taylorSeries 0 f = PowerSeries.map (algebraMap K ℂ) u

/-- Transport assertion. -/
structure Transport (S : PointedArc D) (X : Panel 2 S.J n) : Prop where
  formal : ∃! r, S.Formal r
  roll {r} : S.Formal r → ∃! T, X.Roll r T
  flag : ∃! F, S.HasArcFlag X F
  taylor_formal {r} : S.Formal r → ∀ a : S.J.A,
    Reads (fun s => S.J.eval (S.walk D.zero s) a) (r a)
  taylor_roll {r T} : S.Formal r → X.Roll r T → ∀ i j,
    Reads (fun s => ((X.P S.J.zero)⁻¹ * X.P (S.walk D.zero s)).val i j) (T i j)
  stable {r T F} : S.Formal r → X.Roll r T → S.HasArcFlag X F → S.Stable X r T F

end PointedArc

/-- Transport of flags on every sprig and sound system in the *Arithmetic estimates* setting. -/
class Crest : Prop where
  transport {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      {n : Type} [DecidableEq n] [Fintype n] (S : PointedArc D) {X : Panel 2 S.J n} :
    X.Sound → S.Transport X

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
