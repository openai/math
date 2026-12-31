module

public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedFocus

/-!
# Digit probe quoting one row

Geometric input for pricing (Paper 4, §36).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Digit Traj
open Matrix
open scoped Matrix.Norms.Operator

/-- Test duration (row time). -/
def span (m : Micro) (u : ℝ) : ℝ := u*m.M^300

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One quoted probe, in a fixed environment. -/
structure Quote (E : Env p ι) where
  t : ℝ
  pay : E.Shell

namespace Quote

variable {E : Env p ι} (q r : Quote E)

/-- Price on a trajectory, not yet adding the message displacement term. -/
def fee (T : Traj p ι) : ℝ :=
  E.geom.cost (q.pay ⊔ E.path T.M q.t) - E.base * q.t

/-- Squared probe separation, not yet adding the message displacement term. -/
def sq : ℝ :=
  E.geom.dSq q.pay r.pay - E.base * (q.t-r.t)^2

/-- Squared probe norm, not yet adding the message displacement term. -/
def normSq : ℝ :=
  E.geom.dSq q.pay E.geom.std - E.base * q.t^2

/-- lit -/
def Lit (K : ℝ) : Prop :=
  ∃ lo hi, E.Bracket K lo hi ∧ E.Fits lo hi q.t q.pay

def Pair (K : ℝ) : Prop :=
  ∃ lo hi, E.Bracket K lo hi ∧ E.Fits lo hi q.t q.pay ∧ E.Fits lo hi r.t r.pay

/-- Through the test span and halfway (the price calculation
actually subtracts two responses). -/
def Clear (K D : ℝ) (T : Traj p ι) : Prop :=
  E.Bounds T D ∧
  ∃ lo hi, E.Bracket K lo hi ∧ E.Fits lo hi q.t q.pay ∧
    E.Fits lo hi D (E.path T.M D) ∧
    E.Fits lo hi (D/2) (E.path T.M (D/2))

/-- Certified price for trajectory T. -/
def Heard (m : Micro) (u σ : ℝ) (T : Traj p ι) (c : ℝ) : Prop :=
  ∃ (T' : Traj p ι) (g : GL ι ℝ),
    T.See T' g (span m u) ∧
    ‖g.val - 1‖ ≤ σ / (m.bandwidth * m.M^500) ∧
    q.Clear m.coarse (span m u) T' ∧
    c = q.fee T'

theorem Clear.lit {q : Quote E} {K D T} (h : q.Clear K D T) : q.Lit K := by
  obtain ⟨_,_,h,k,-⟩ := h.2
  exact ⟨_,_,h,k⟩

theorem Heard.lit {q : Quote E} {m u σ T c} (h : q.Heard m u σ T c) :
    q.Lit m.coarse := by
  obtain ⟨_,_,-,-,h,-⟩ := h
  exact h.lit

end Quote
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
