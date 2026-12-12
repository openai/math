module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.Certificates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkedTransport

/-!
# Scalar bounds for the Fourier frame coefficients

State the Laurent-series bounds at both ends of a frame operator. The required
frequencies are selected by vanishing of a high finite difference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open Polylogarithm (Shape)
open FourierFrames Calibration TorusPaths Filter PowerSeries

/-- Cost schedule. The setup fee `K` is unrestricted: it can absorb the number
of sheets, cyclotomic level, size of the code, etc. Only marginal cost per mode matters. -/
def riderCost (k K : ℝ) (n : ℕ) : ℝ := K + 100 * k^2 * n

section

variable {s : Shape} {c : s.Code} {q : s.Q} {N : ℕ} [NeZero N]

/-- Tapes for terms in shift, translation cord and shear cord. -/
structure Rider (m : HeightBudget) (k K : ℝ) (a : Shot → EndpointSeries s c q N) : Prop where
  x (n : ℕ) :
    ScalarBound m (fun S => (a S).x ^ n) 0 (riderCost k K n) (riderCost k K n)
  v (n : ℕ) (j : ℤ) (hj : j.natAbs < N) :
    ScalarBound m (fun S => coeff n ((a S).v q ^ j).val)
      0 (riderCost k K n) (riderCost k K n)
  w (n : ℕ) (j : s.Sheet c q (ZMod N) → ℤ) (hj : ∀ i, (j i).natAbs < N)
      (low : ∀ a, Radicals.cyclicDifference^[s.R] (fun b => (j (a,b) : ZMod N)) = 0) :
    ScalarBound m (fun S => coeff n (∏ i, (a S).w i ^ j i).val)
      0 (riderCost k K n) (riderCost k K n)

end

/-- Scalar arithmetic input for gate costs. -/
def ScalarFrameBound : Prop :=
  ∀ {I : Type} {p n L : ℕ} [Fact p.Prime]
    {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet C z t tc L} {B : Base P}
    (A : Preset B) (s : ℝ), s ∈ C.interval →
  ∀ (r : PolylogEncodingShape P.h P.sel) (e : PathStep (ThetaLimit n)) (arc : Bool),
    ∀ᶠ i in C.U, ∀ (N : ℕ) [NeZero N] (M : Marks A i N) (c : r.shape.Code),
      Fueled r c e arc (C.k i) C.a →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ U, (U = e.src .v ∨ U = e.dst .v .w) →
        Rider (heightBudget M arc s) (C.k i) K (fun S => (M.stay arc S r c e U).expand (S.σ M.ζ))

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
