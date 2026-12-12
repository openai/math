module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Eisenstein series and single-valued primitives

For the calculation of modular zeta extension regulators. This file gives
definitions and an assembly interface for their properties.

Our weight is `m+2`. We will use two *differences* of rows throughout, so
that all series here make sense also at weight 2 and we need neither the
Hecke trick nor analytic continuation. There are no powers of `2πi` in our
normalizations; the period class of
`eis m r s z • v(z)^⊗m dz`, with `v(z) = (z,1)`, is real in these conventions.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

variable {M : ℕ}

/-- Lattice term, twisted by translation by an M-torsion point. -/
def lat (r : ZMod M) (z : ℂ) (p : ℤ × ℤ) : ℂ :=
  p.1 * z + p.2 + r.val / (M : ℂ)

def eis (m : ℕ) (r s : ZMod M) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, (1 / lat r z p ^ (m+2) - 1 / lat s z p ^ (m+2))

/-- The period column. -/
def v (z : ℂ) (b : Fin 2) : ℂ := if b = 0 then z else 1

abbrev Bits (m : ℕ) := Fin m → Fin 2

/-- Primitive kernel. If `j = c z + d` with real c,d not both zero,
this interpolates from conjugate to holomorphic along a straight line. -/
def lineKernel {m : ℕ} (z j : ℂ) (b : Bits m) : ℂ :=
  (z - conj z) / (j * conj j) *
  ∫ t : ℝ in (0:ℝ)..1, ∏ i : Fin m,
    ((t:ℂ) * (v z (b i) / j) + (1 - (t:ℂ)) * conj (v z (b i) / j))

/-- Single-valued primitive, differential = holomorphic side minus its conjugate. -/
def P (m : ℕ) (r s : ZMod M) (z : ℂ) (b : Bits m) : ℂ :=
  ∑' p : ℤ × ℤ, (lineKernel z (lat r z p) b - lineKernel z (lat s z p) b)

/-- Contract primitive with the conjugate period column via the m-fold
determinant pairing. -/
def contracted (m : ℕ) (r s : ZMod M) (z : ℂ) : ℂ :=
  ∑ b : Bits m, P m r s z b * ∏ i : Fin m, if b i = 0 then 1 else -conj z

/-- Global polynomial growth using `z` and `(im z)⁻¹`. -/
def PolyBound {E : Type*} [Norm E] (f : ℂ → E) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ C * (1 + ‖z‖ + z.im⁻¹)^d

/-- Basic properties of one difference. -/
structure EisProps (m : ℕ) (r s : ZMod M) : Prop where
  summable {z : ℂ} (hz : 0 < z.im) : Summable fun p : ℤ × ℤ =>
    (1 / lat r z p ^ (m+2) - 1 / lat s z p ^ (m+2))
  differentiableAt {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (eis m r s) z
  polyBound : PolyBound (eis m r s)
  polyBoundP : PolyBound (P m r s)
  contDiffP {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (P m r s) z
  fderivP {z : ℂ} (hz : 0 < z.im) (w : ℂ) (b : Bits m) :
    (fderiv ℝ (P m r s) z w) b =
      eis m r s z * (∏ i, v z (b i)) * w - conj (eis m r s z * (∏ i, v z (b i)) * w)
  conjP {z : ℂ} (hz : 0 < z.im) (b : Bits m) :
    conj (P m r s z b) = -P m r s z b
  slash {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 M) (z : ℍ) :
    eis m r s ↑(γ • z) =
      ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))^(m+2) * eis m (r * (γ 1 1 : ZMod M)) (s * (γ 1 1 : ZMod M)) ↑z
  slashP {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 M) (z : ℍ) (b : Bits m) :
    P m r s ↑(γ • z) b =
      ∑ c : Bits m, (∏ i, (γ (b i) (c i) : ℂ)) * P m (r * (γ 1 1 : ZMod M)) (s * (γ 1 1 : ZMod M)) z c
  neg {z : ℂ} (hz : 0 < z.im) : eis m (-r) (-s) z = (-1)^m * eis m r s z
  negP {z : ℂ} (hz : 0 < z.im) (b : Bits m) : P m (-r) (-s) z b = (-1)^m * P m r s z b
  sub {t : ZMod M} (ht : t ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    eis m r t z - eis m s t z = eis m r s z
  subP {t : ZMod M} (ht : t ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    P m r t z - P m s t z = P m r s z

class EisSpec : Prop where
  props (m : ℕ) {M : ℕ} [NeZero M] {r s : ZMod M} (hr : r ≠ 0) (hs : s ≠ 0) :
    EisProps m r s
  summable_single {m : ℕ} (hm : 0 < m) {M : ℕ} [NeZero M] {r : ZMod M} (hr : r ≠ 0)
      {z : ℂ} (hz : 0 < z.im) :
    Summable fun p : ℤ × ℤ => 1 / lat r z p ^ (m+2)

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
