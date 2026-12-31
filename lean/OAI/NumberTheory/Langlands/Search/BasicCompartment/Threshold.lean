module

public import OAI.NumberTheory.Langlands.Search.Compartment
import OAI.NumberTheory.Langlands.GaussianThreshold
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Search.LiftPair

/-!
# Gaussian compartment threshold price
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.BasicCompartment

open ProbabilityTheory

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {Λ : ℝ} {D : Degree L} {E : Degree S} {H : Score L → Score S}
  (h : BasicCompartment Λ D E H)

include h

/-- Threshold formula in search units. -/
theorem threshold {f} (hf : Score.Bounded f) (s : ℝ) :
    ↑(den L * Λ ^ 2) * E ((H f).ge s) =
      ↑(gaussianPDFReal 0 (f.pair f / (den L * Λ ^ 2)).toNNReal s) * D.lovasz f := by
  have hD : D.hn.L2 := by
    rw [h.source.hn_eq_zero]
    exact (0 : Score2 L).l2
  have hE : E.hn.L2 := by
    rw [h.target.hn_eq_zero]
    exact (0 : Score2 S).l2
  have h0 : E.total = 0 := by rw [Degree.total, h.target.2]; rfl
  have liftScale (x : Score2 L) (t : ℝ) :
      H (x.scale t) = (H x).scale t := h.scale x.l2 t
  have liftProxOne (x : Score2 L) (y : Score2 S) (hx : x.Bounded)
      (hy : H x = y) : H (D.proxAt 1 x) = E.proxAt 1 y := by
    rw [D.toScore_proxAt_one hD, h.hn hx, E.toScore_proxAt_one hE, hy]
  let x : Score2 L := ⟨f, hf.l2⟩
  let y : Score2 S := ⟨H f, h.l2 hf.l2⟩
  have liftProx (t : ℝ) (ht : 0 < t) : H (D.proxAt t x) = E.proxAt t y := by
    rw [D.proxAt_from_one hD ht, E.proxAt_from_one hE ht, liftScale _ _,
      liftProxOne (x.scale t⁻¹) (y.scale t⁻¹) (hf.scale _) (liftScale x _)]
    rfl
  have hg (t) (ht : 0 < t) : IsGaussian (y.pairLaw (E.proxAt t y)) := by
    rw [← liftProx t ht]
    exact h.isGaussian_pairLaw hf.l2 (D.proxAt t x).l2
  have hy : y.mean = 0 := h.mean hf.l2
  have hd : dist y 0 ^ 2 = f.pair f / (den L * Λ ^ 2) := by
    rw [← pairing_self, Score2.pairing_eq]
    exact h.pair hf.l2 hf.l2
  rw [← h.lovasz hf, E.gaussian_threshold hE h0 hy hg, hd, mul_left_comm]

end OAI.NumberTheory.Langlands.Search.BasicCompartment
