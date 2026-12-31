module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI
public import OAI.NumberTheory.Langlands.Normalized
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian markers from a tangent realization after calibration

Score realization at basepoint: incidence of singleton tangents, laws, retained
rectangle bounds for a certain orthogonal pair. Generates canonical Gaussian
markers in a common isometric flat indexed by rank-one tensors. Quantitative
approximation in terms of singleton graphs. Interface; proof in companion files.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov OAI.NumberTheory.Langlands.GaloisReciprocity.Response

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Realization of singleton tangents and cold auxiliary tangents. -/
structure Realization (g : Graph b M) (A : Type) [CompleteLattice A] [Ranked A] where
  line : M → Vec ι → Score2 A
  minus : Vec ι → Score2 A
  pos : 0 < rk (⊤ : A)
  pair_line (v : M) {x : Vec ι} (hx : x ≠ 0) (w : M) {y : Vec ι} (hy : y ≠ 0) :
    (line v x).npair (line w y) = (g.line v x).tpair (g.line w y) p
  pair_minus {e f} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    (minus e).npair (minus f) =
      (b.plus (-Herm.square e)).tpair (b.plus (-Herm.square f)) p
  pair_mixed (v : M) {x : Vec ι} (hx : x ≠ 0) {e} (he : ‖e‖ = 1) :
    (line v x).npair (minus e) = (g.line v x).tpair (b.plus (-Herm.square e)) p
  law {v : M} (hv : ‖v‖ = 1) {x : Vec ι} (hx : x ≠ 0) :
    (line v x).nlaw = gaussianReal 0 1
  rectangle {v : M} (hv : ‖v‖ = 1) {x y : Vec ι} (hxy : LinearIndependent ℂ ![x, y])
    (horth : 1 + ⟪x, y⟫_ℂ = 0) (a d : ℝ) :
    nrk ((line v x).ge a) * nrk ((line v y).ge d) ≤
      nrk ((line v x).ge a ⊓ (line v y).ge d)

variable {g : Graph b M} {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

structure Realization.Output (R : Realization g A) (L : M → Vec ι → Score2 A) : Prop where
  pair (v w : M) (e f : Vec ι) :
    (L v e).npair (L w f) = 2 * (⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ).re
  law (v : M) (e : Vec ι) :
    (L v e).nlaw = gaussianReal 0 ((L v e).npair (L v e)).toNNReal
  approx (v : M) {e : Vec ι} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    (L v e).nd2 (((R.line v (t • e)).toScore.scale t) + (R.minus e).toScore.scale t) ^ 2 =
      2 * ‖v‖ ^ 4 / (t ^ 2 + ‖v‖ ^ 2)

end

class Markers : Prop where
  exists_output {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace X] [CAT0 X] {g : Graph b M}
    {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    (hdim : 4 ≤ Fintype.card ι)
    (hc : ∀ v, ‖v‖ = 1 → g.Calibrated v)
    (R : Realization g A) :
    ∃ L, R.Output L

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
