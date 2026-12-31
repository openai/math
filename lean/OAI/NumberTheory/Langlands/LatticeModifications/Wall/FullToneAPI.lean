module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income

/-!
# Interfaces for the last paragraph of the center trace calculation

`FullTone` allows extension of the smooth trace formula to classes with
coefficients in any Canvas (e.g. all continuous functions vanishing at
infinity in the concrete interpretation). RHS: wider functional (e.g. mean
on a plaque), applied to the wider echo after the adjoint action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory DG Lab MeasureTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]

namespace Canvas

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- Weight-continuous on inject generators. -/
def Regular (f : MarkCH D.wtRep w →ₗ[ℂ] M) : Prop :=
  ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt),
    Continuous (fun u => f (MarkCH.inject D.wtRep x u))

/-- Criterion that characterizes the extension. -/
structure Continues (C : Canvas D) (f : MarkCH D.wtRep w →ₗ[ℂ] M)
    (g : MarkCH C.rep w →ₗ[ℂ] M) : Prop where
  continuous {a} (x : Op (bounded R.p R.k R.σ w a).toPt) :
    Continuous (fun u => g (MarkCH.inject C.rep x u))
  inject {a} (x : Op (bounded R.p R.k R.σ w a).toPt) (u) :
    g (MarkCH.inject C.rep x (C.inc u)) = f (MarkCH.inject D.wtRep x u)

/-- Extend by continuity. (Has the intended semantics when f is regular, target
complete and standard ambient hypotheses.) -/
def further (C : Canvas D) (f : MarkCH D.wtRep w →ₗ[ℂ] M) :
    MarkCH C.rep w →ₗ[ℂ] M :=
  Classical.epsilon (C.Continues f)

/-- Reading of a general empty-word state as weight in the *full* (closed) space.
Unlike smooth Echo, does not attempt to land in C itself. -/
def echo (C : Canvas D) : MarkCH C.rep [] →ₗ[ℂ] (full D).space :=
  C.further ((full D).inc.toLinearMap ∘ₗ MarkCH.echo D.wtRep)

end Canvas

variable {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} [WTProgram R] {V : Venue (orthant σ)}

/-- WT program readout applied to wider classes. -/
def WTProgram.wide (A : Ordnance S) (d : Dial S σ) (i : R.I) (j : ℕ)
    (e : (S.profile i).Aux → ℕ) (C : Canvas A.D) (μ : (A.alcove d).Stamp) :
    MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ :=
  C.further (run A d i j e μ)

/-- Income in all weights. -/
def Ordnance.ChartBook.Bounty.wide (p : (A.alcove d).Bounty V) (i : R.I)
    (j : ℕ) (e : (S.profile i).Aux → ℕ) (C : Canvas A.D) :
    MarkCH C.rep (S.profile i).word →ₗ[ℂ] (V.C.Obj → ℂ) :=
  LinearMap.pi fun X => WTProgram.wide A d i j e C (p.stamp X)

variable [MarkActionLaws R.p R.k R.n R.E]
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (p : (A.alcove d).Bounty V)

/-- The two bridge statements consumed by the trace theorem. -/
structure FullTone : Prop where
  charge (C : Canvas A.D) (α) :
    IsCharge (C := V.C.triCat) (p.wide i j e C α)
  trace (f : A.D.plaques.weights →L[ℂ] ℂ)
      (m : Corr R.p R.k (S.profile i).word []) (r : ℂ) (X Y : V.C.Obj)
      (h : ∀ β, p.income i j e β X - p.income i j e β Y =
        r * f (MarkCH.echo _ (MarkCH.act A.D.wtRep m β)))
      (C : Canvas A.D) (α) :
    p.wide i j e C α X - p.wide i j e C α Y =
      r * (Canvas.full _).wider f (C.echo (MarkCH.act C.rep m α))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
