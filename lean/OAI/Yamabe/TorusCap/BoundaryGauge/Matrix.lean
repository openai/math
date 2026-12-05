module
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Tactic.NoncommRing

namespace OAI

/-!
# Slice uniqueness calculation

Let D be the covariant derivative induced by a constant matrix connection c.
Assume a gap estimate controlling D by ∆ (proven separately via Fourier).
For D-coclosed small matrix 1-forms a,b, gauge transformation Q relating the
two implies DQ=0. Indeed DQ=Qa−bQ implies ∆Q=(DQ)a−b(DQ).

Generalize to DQ=Qa−bQ−w: div w=0 iff DQ=0. This also handles infinitesimal
gauge transformations in the slice transversality argument.
-/

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge.Matrix

open Yamabe.Manifolds

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    (c : Fin 3 → R)

@[expose] def D (i : Fin 3) (Q : Tor3 → R) (y : Tor3) : R :=
  sliceDerivative i Q y + (c i * Q y - Q y * c i)

@[expose] def div (a : Fin 3 → Tor3 → R) (y : Tor3) : R :=
  ∑ i, D c i (a i) y

@[expose] def lap (Q : Tor3 → R) : Tor3 → R :=
  div c (fun i => D c i Q)

/-- Qualitative consequence of the spectral gap. -/
@[expose] def Gap (δ : ℝ) : Prop :=
  ∀ Q : Tor3 → R, Smooth 1 Q → (∀ i, Smooth 1 (D c i Q)) →
    (∀ y, ‖lap c Q y‖ ≤ δ * ∑ i, ‖D c i Q y‖) →
    ∀ i y, D c i Q y = 0

variable {Q U V : Tor3 → R}

theorem continuous_D (hQ : Smooth 1 Q) (i) : Continuous (D c i Q) :=
  (continuous_sliceDerivative hQ i).add
    ((continuous_const.mul hQ.continuous).sub (hQ.continuous.mul continuous_const))

private theorem D_zero (i) (y) : D c i 0 y = 0 := by simp [D, sliceDerivative_zero]

private theorem D_sub (hU : Smooth 1 U) (hV : Smooth 1 V) (i) (y) :
    D c i (U - V) y = D c i U y - D c i V y := by
  simp only [D, sliceDerivative_sub hU hV, Pi.sub_apply, sub_mul, mul_sub]
  abel

private theorem D_mul (hU : Smooth 1 U) (hV : Smooth 1 V) (i) (y) :
    D c i (U * V) y = D c i U y * V y + U y * D c i V y := by
  have h : sliceDerivative i (U * V) y = sliceDerivative i U y * V y + U y * sliceDerivative i V y :=
    sliceDerivative_bilin hU hV (ContinuousLinearMap.mul ℝ R) i y
  simp only [D, h, Pi.mul_apply]
  noncomm_ring

private theorem lap_eq {a b w : Fin 3 → Tor3 → R}
    (ha : ∀ i, Smooth 1 (a i)) (hb : ∀ i, Smooth 1 (b i)) (hw : ∀ i, Smooth 1 (w i))
    (ha0 : ∀ y, div c a y = 0) (hb0 : ∀ y, div c b y = 0)
    (hQ : Smooth 1 Q)
    (h : ∀ i, D c i Q = Q * a i - b i * Q - w i) (y) :
    lap c Q y = (∑ i, (D c i Q y * a i y - b i y * D c i Q y)) - div c w y := by
  have h' i :
      D c i (D c i Q) y =
        (D c i Q y * a i y + Q y * D c i (a i) y) -
        (D c i (b i) y * Q y + b i y * D c i Q y) - D c i (w i) y := by
    have h1 : Smooth 1 (Q * a i) := hQ.mul (ha i)
    have h2 : Smooth 1 (b i * Q) := (hb i).mul hQ
    have h3 : Smooth 1 (Q * a i - b i * Q) := h1.sub h2
    conv_lhs => rw [h i]
    rw [D_sub c h3 (hw i), D_sub c h1 h2, D_mul c hQ (ha i), D_mul c (hb i) hQ]
  simp only [lap, div, h', Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold div at ha0 hb0
  rw [← Finset.mul_sum, ← Finset.sum_mul, ha0 y, hb0 y, mul_zero, zero_mul, add_zero,
    zero_add]

omit [NormedAlgebra ℝ R] in
private theorem bound {a b : R} {δ : ℝ} (ha : ‖a‖ ≤ δ/2) (hb : ‖b‖ ≤ δ/2) (x : R) :
    ‖x*a - b*x‖ ≤ δ * ‖x‖ := by
  calc
    _ ≤ ‖x‖ * ‖a‖ + ‖b‖ * ‖x‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
    _ ≤ ‖x‖ * (δ/2) + (δ/2) * ‖x‖ := by gcongr
    _ = _ := by ring

theorem div_iff {δ : ℝ} (hgap : Gap c δ) (a b w : Fin 3 → Tor3 → R)
    (ha : ∀ i, Smooth 1 (a i)) (hb : ∀ i, Smooth 1 (b i)) (hw : ∀ i, Smooth 1 (w i))
    (ha0 : ∀ y, div c a y = 0) (hb0 : ∀ y, div c b y = 0)
    (haδ : ∀ i y, ‖a i y‖ ≤ δ/2) (hbδ : ∀ i y, ‖b i y‖ ≤ δ/2)
    (hQ : Smooth 1 Q)
    (h : ∀ i y, D c i Q y = Q y * a i y - b i y * Q y - w i y) :
    (∀ y, div c w y = 0) ↔ ∀ i y, D c i Q y = 0 := by
  have h' i : D c i Q = Q * a i - b i * Q - w i := funext (h i)
  have hl := lap_eq c ha hb hw ha0 hb0 hQ h'
  constructor
  · intro hw0
    apply hgap Q hQ
    · intro i
      rw [h' i]
      exact ((hQ.mul (ha i)).sub ((hb i).mul hQ)).sub (hw i)
    · intro y
      rw [hl y, hw0 y, sub_zero, Finset.mul_sum]
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => bound (haδ i y) (hbδ i y) _)
  · intro h0 y
    have hz : lap c Q y = 0 := by
      unfold lap div
      refine Finset.sum_eq_zero fun i _ => ?_
      change D c i (D c i Q) y = 0
      rw [show D c i Q = 0 from funext (h0 i), D_zero]
    rwa [hl y, Finset.sum_eq_zero (fun i _ => by rw [h0, zero_mul, mul_zero, sub_self]),
      zero_sub, neg_eq_zero] at hz

end Yamabe.TorusCap.BoundaryGauge.Matrix

end

end

end OAI
