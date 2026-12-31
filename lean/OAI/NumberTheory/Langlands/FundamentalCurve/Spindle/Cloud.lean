module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Toll
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Cloud: A-side carrier criterion at the output of stopping

Here all bookkeeping with A is vertical; horizontal finiteness and
bounds follow from pinning, not needed anymore in this API.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac ENNReal
open Var Mirror Filter Topology

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C] {S : Stage M N C}
variable {Λ I : Type} {x : I → C}

namespace Sleeve

variable {X : C} (l : Sleeve S X)

def expect (f : Fin l.n → ℝ) := ∑ i, l.prob i * f i

/-- Total centered width at Y. -/
def tension (Y : M.Sq l.s.slot) : ℝ≥0∞ :=
  ∑ i, fuel (fun u : l.F.Cell i => l.s.reg u.val)
    (fun u => l.d Y u.val - l.d Y (l.F.lo i) - M.eval (l.slope i) Y * rk u)

end Sleeve

/-- Raw triple expansion for symmetric toll matrix. -/
def dots (Q : Matrix (Fin 2) (Fin 2) ℤ) : Triple :=
  ![(Q 0 0 : ℝ) - Q 0 1, (Q 1 1 : ℝ) - Q 0 1, Q 0 1]

def Negative.dot (r : Negative S x Λ) (τ : BaseToll Λ) (i : I) :=
  dots ∘ τ ∘ r.tag i

variable (U : UFrame I) (r : Negative S x Λ) (τ : BaseToll Λ)

structure Seasons : Prop where
  valid (i) : (r.tray i).Valid
  symm (a) : (τ a).IsSymm
  mean (j) : Tendsto (fun i => (r.tray i).expect (fun k => r.dot τ i k j)) U.f (𝓝 0)
  dt : Tendsto (fun i => (r.tray i).expect (fun k => det (r.dot τ i k))) U.f (𝓝 0)

structure Fair (p : ∀ i, (r.tray i).Band) (g : ∀ i, Fin (r.tray i).n → Triple) : Prop
    extends Seasons U r τ where
  labels (i) : (r.tray i).Labels (p i) (g i)
  e (y z) : Tendsto (fun i => (r.tray i).error (p i) y z) U.f (𝓝 0)
  v (y) : Tendsto
    (fun i => ((r.tray i).tension (slotSq M (p i) y)).toReal / len C (x i)) U.f (𝓝 0)
  fourth : ∃ B, ∀ᶠ i in U.f, ∀ j, (r.tray i).expect (fun k => (g i k j)^4) ≤ B
  cross (y z) : Tendsto (fun i => (r.tray i).expect
      (fun k => diag (g i k) y * diag (r.dot τ i k) z))
    U.f (𝓝 (M.a * dotProduct y z ^ 2))

def Cloud : Prop := ∃ p g, Fair U r τ p g

def IsCloud : Prop := (∀ i, len C (x i) = 1) ∧ Cloud U r τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
