module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Buffered
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.JoinAPI

/-!
# B, through the mixed criterion

Abstract B data sufficing for joining over a sheet. The slope on
all probes sees only the symmetric part at B. The assumptions on
sectors refer just to integer probes, as does the mixed buffer condition.
The block inequality is quantified only at forms matching the desired
B Euler on integer probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {X : C} {s : Sheet S X} {J : Type} [Fintype J]

structure RawB (s : Sheet S X) (J : Type) [Fintype J] where
  b : Chart (Sb X) J
  slope : s.ι → Test J →ₗ[ℝ] ℝ
  D : (J → ℤ) → Degree (Sb X)

namespace RawB

variable (R : RawB s J)

structure Valid : Prop where
  sees i x : R.slope i (sym x) = R.slope i x
  only i x : R.slope i (focus 1 x) = R.slope i x
  sectors x (A : Finset s.ι) : R.D x (A.sup s.sector) =
    ↑(∑ i ∈ A, rk (s.sector i) * R.slope i (probeB x))
  semi x i U : U ≤ s.sector i → R.D x U ≤ ↑(rk U * R.slope i (probeB x))
  buffered x (Ξ : M.Sq s.w.pos) : M.PD Ξ →
    s.Buffered Ξ (R.D x) (∑ i, rk (s.sector i) * (M.eval (s.mean i) Ξ * R.slope i (probeB x)))
  block (κ : Fin 2 → ℝ) (e : Form (Test J)) :
    κ 1 = 1 →
    (∀ x y, e (probeB x) (probeB y) =
      ∑ i, rk (s.sector i) *
        (R.slope i (probeB x) * R.slope i (probeB y) - (R.slope i (mixedB κ x y))^2)) →
    BlockB R.b R.D κ e
