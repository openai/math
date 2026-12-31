module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardBasic
public import OAI.NumberTheory.Langlands.Tits.TPair

/-!
# Singleton calibration and response transfer

Interface. Derivations in companion modules.
-/

@[expose] public section

noncomputable section

open OAI.Probability.Langlands

open scoped InnerProductSpace
open Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}
  {b c : Bath ι p} {M : Type}

section
variable [AddCommGroup M] [Module ℂ M]

/-- Exact calibration for a marker of nominal norm one. -/
def Calibrated (g : Graph b M) (v : M) : Prop :=
  ∀ ⦃x : Vec ι⦄, x ≠ 0 → ∀ H,
    (g.line v x).tpair (b.plus H) p = ⟪Herm.square x, H⟫_ℝ / (1 + ‖x‖ ^ 2)

/-- Scalar response in a unit auxiliary direction, normalized to vanish at
the identity strength. Increasing `t` scales **covariance** along `e` by
`exp (2 * t)` (on either orientation's chosen bath), **weakening** the probe
to strength `exp (-2 * t)`. -/
def response (g : Graph b M) (v : M) (e : Vec ι) (t : ℝ) : ℝ :=
  (g.line v e).busemann p (b.pt (Cov.exp (t • Herm.square e))) - t

def TraceGoal (g : Graph b M) (v : M) (e : Vec ι) : Prop :=
  ∀ ⦃t s : ℝ⦄, 0 < t → t ≤ s →
    g.response v e t - g.response v e s ≤ Real.exp (-2 * t) / 2

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

/-- Main abstract response package. -/
class Theory : Prop where
  /-- Independence of unit auxiliary direction. -/
  response_eq {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}
    {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) (v : M) {e e' : Vec ι}
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    g.response v e = g.response v e'

  /-- Covariance velocity testing in a mixed direction invisible to the graph. -/
  tpair_cross {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}
    {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) {n : ℕ}
    (v : Fin n → M) {x : Fin n → Vec ι} (hx : LinearIndependent ℂ x)
    (y z : Vec ι) (hy : ∀ i, ⟪x i, y⟫_ℂ = 0) :
    (g.ep v x).tpair (b.plus (Herm.cross y z)) p = 0

  /-- One auxiliary axis suffices for calibration. -/
  calibrated_of_tpair {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}
    {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M)
    (v : M) {e : Vec ι} (he : ‖e‖ = 1)
    (h : ∀ c : ℝ, 0 < c → (g.line v (c • e)).tpair (b.plus (Herm.square e)) p =
      c ^ 2 / (1 + c ^ 2)) :
    g.Calibrated v

  /-- Orthogonality for two graphs of one calibrated marker. -/
  orthogonal {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}
    {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) (v : M)
    (h : g.Calibrated v) {x y : Vec ι}
    (hxy : LinearIndependent ℂ ![x, y]) (horth : 1 + ⟪x, y⟫_ℂ = 0) :
    (g.line v x).tpair (g.line v y) p = 0

  /-- Transfer of response via nesting at the tangent level. -/
  transfer {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b : Bath ι p}
    {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) {n : ℕ}
    (v : Fin n → M) (w : M) (i : Fin n)
    (hdim : n ≤ Fintype.card ι)
    (hnest : ∀ x, LinearIndependent ℂ x →
      ∃ τ : Tits X, dist τ 0 = 1 ∧
        (∀ H, τ.tpair (b.plus H) p = (g.line w (x i)).tpair (b.plus H) p) ∧
        1 ≤ τ.tpair (g.ep v x) p)
    {e : Vec ι} (he : ‖e‖ = 1) (h : ∀ j, j ≠ i → g.TraceGoal (v j) e) :
    g.response w e = g.response (v i) e

  /-- Simultaneous sharpness and opposition. -/
  calibrate {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] [CompleteSpace X] {p : X} {b c : Bath ι p}
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {g : Graph b M} {h : Graph c M} (hd : g.Dual h) (hdim : 2 ≤ Fintype.card ι)
    {v : M} (hv : ‖v‖ = 1) {e : Vec ι} (he : ‖e‖ = 1)
    (hg : g.TraceGoal v e) (hh : h.TraceGoal v e) :
    g.Calibrated v ∧ h.Calibrated v ∧
      ∀ x, x ≠ 0 → (g.line v x).tpair (h.line v x) p = -1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
