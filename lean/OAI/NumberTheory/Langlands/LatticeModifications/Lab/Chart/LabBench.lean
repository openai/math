module

public import OAI.NumberTheory.Langlands.Fare
public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.Euler.Core

/-!
# Benchmarks for priced charts

A `Bench d` consists of holomorphic polynomial charges of degree ≤ d, continuity
of the price family, an initial disk estimate on the directional derivative of the
charge for any imaginary motion paid for by the imaginary point, regularity, and vertical
estimates for the increase of mass and change of charge and window costs. These
give good collapse properties at faces of the tube (see `Fare`).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Chart

variable {ι : Type} {L : Lab ι} {C : TriCat}

/-- Charge polynomial along a line. -/
def line (P : L.Chart C) (z v : ι → ℂ) (X : C) : Polynomial ℂ :=
  Euler.line (-z) (-v) (P.χ X)

/-- Universal constant for vertical estimates. -/
def vertK (d : ℕ) : ℝ := 1000 * (d + 1)

structure Bench (P : L.Chart C) (d : ℕ) : Prop where
  regular {z} : z ∈ L.tube → (P.price z).Regular
  cont : ContinuousOn P.price L.tube
  degree (X) : (P.χ X).totalDegree ≤ d
  charge {z} (hz : z ∈ L.tube) (X) : (P.price z).Z X = MvPolynomial.eval (-z) (P.χ X)
  initial {z} (hz : z ∈ L.tube) {y} (hy : L.NN y) (h : L.Le y (im z)) (X) :
    ‖2 * (P.line z (rc y) X).coeff 1 + Complex.I * d * (P.price z).Z X‖ ≤ d * (P.price z).mass X
  rise {z} (hz : z ∈ L.tube) {y} (hy : L.NN y) (X) :
    Fare.Rise (vertK d) ((P.price z).fare X) ((P.price (z + ic y)).fare X)
  delta {z} (hz : z ∈ L.tube) {y} (hy : L.NN y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X) :
    (P.price (z + t • ic y)).mass X - (P.price z).mass X ≤
      vertK d * t * (P.price (z + ic y)).mass X

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
