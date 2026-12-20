module

public import OAI.NumberTheory.ShaAV.Smooth.Basic
public import OAI.NumberTheory.ShaAV.Inf.Arc

/-!
# Formal parameter charts

For parameters regular at a center we choose the formal inverse expansion there.
`SmoothKit` packages the two smoothness theorems we need: tangent dimension
is constant, and these formal inverses always exist.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV
namespace AV.Params

variable {X : AV} (p : X.Params)

/-- Parameter values on infinitesimal points (in the identity chart). -/
def evalInf {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (ξ : X.Inf R) (a : Fin X.g) : R :=
  ∑ j, algebraMap ℂ R (p.mat a j) * ξ.aff X.den j

/-- An arc centered at `x` parametrized by the coordinates `p`. -/
def IsArc (x : X) (ξ : X.Arc (Fin X.g)) : Prop :=
  ξ.base = x ∧ ∀ a, p.evalInf ξ a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a)

open Classical in
/-- Formal inverse arc at `x`. Used when the parameters are regular there. -/
def arc (x : X) : X.Arc (Fin X.g) :=
  if h : ∃ ξ, p.IsArc x ξ then h.choose else X.lift x

@[simp] theorem arc_base (x : X) : (p.arc x).base = x := by
  unfold arc
  split
  · rename_i h
    exact h.choose_spec.1
  · rfl

end AV.Params

/-- Smoothness theorems for abelian varieties. -/
class SmoothKit : Prop where
  dim (X : AV) (x : X) (i : X.ι) : X.coord x i ≠ 0 →
    Module.finrank ℂ (X.tangent x i) = X.g
  exists_arc {X : AV} (p : X.Params) (x : X) : p.Reg x → ∃ ξ, p.IsArc x ξ

namespace AV

variable [SmoothKit]

theorem finrank_tangent (X : AV) {x : X} {i : X.ι} (hne : X.coord x i ≠ 0) :
    Module.finrank ℂ (X.tangent x i) = X.g :=
  SmoothKit.dim X x i hne

namespace Params

variable {X : AV} (p : X.Params)

theorem evalInf_arc {x : X} (hx : p.Reg x) (a : Fin X.g) :
    p.evalInf (p.arc x) a = MvPowerSeries.X a + MvPowerSeries.C (p.eval x a) := by
  have h := SmoothKit.exists_arc p x hx
  rw [arc, dif_pos h]
  exact h.choose_spec.2 a

theorem evalInf_arc_zero (a : Fin X.g) :
    p.evalInf (p.arc 0) a = MvPowerSeries.X a := by
  rw [p.evalInf_arc p.reg_zero, p.eval_zero]
  simp

end Params
end AV
end SAV
