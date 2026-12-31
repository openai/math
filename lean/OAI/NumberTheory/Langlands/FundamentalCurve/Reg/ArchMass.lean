module

public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.TimeGroup.Marginal
public import OAI.NumberTheory.Langlands.BetaDefs
import OAI.NumberTheory.Langlands.RegBasic

/-! # The folded Archimedean marginal -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open Langlands

open _root_.MeasureTheory _root_.NumberField Set Langlands.TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
/-- Absolute-time pushforward of symmetric contact. -/
@[expose] def ArchMass : Prop :=
  ∀ (x : PlacePt K) (p : InfinitePlace ℚ), x.rational = p.toPlace →
    x.symContact.map (fun z => |z.1.toAdd|) = (2 : ENNReal) • archMeasure (1/2)

private lemma fold_symm (μ : Measure ℝ) (h0 : μ {0} = 0) (hn : μ.map Neg.neg = μ) :
    μ.map (fun t => |t|) = (2 : ENNReal) • μ.restrict (Ioi 0) := by
  ext s hs
  let S := s ∩ Ioi 0
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, Measure.restrict_apply hs,
    smul_eq_mul, two_mul]
  have h : μ (Neg.neg ⁻¹' S) = μ S := by
    rw [← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ioi), hn]
  change _ = μ S + μ S
  calc
    _ = μ ((Neg.neg ⁻¹' S) ∪ S) := by
      apply measure_congr
      have : ∀ᵐ t ∂μ, t ≠ 0 := by simpa [ae_iff] using h0
      filter_upwards [this] with t ht
      apply propext
      change |t| ∈ s ↔ (-t ∈ s ∧ 0 < -t) ∨ t ∈ s ∧ 0 < t
      rcases ht.lt_or_gt with h|h
      · simp [abs_of_neg h, h, h.not_gt]
      · simp [abs_of_pos h, h, h.not_gt]
    _ = _ := by
      rw [measure_union _ (hs.inter measurableSet_Ioi), h]
      exact disjoint_left.mpr fun t ha hb =>
        not_lt_of_ge (neg_nonpos.mpr ((show 0 < t from hb.2).le)) ha.2

private lemma marginal (x : PlacePt K)
    (h : (x.contact.map (fun z => z.1.toAdd)).restrict (Ioi 0) = positiveMarginal 0) :
    (x.symContact.map (fun z => z.1.toAdd)).restrict (Ioi 0) = archMeasure (1/2) := by
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-t/2))
  change ((x.contact.withDensity (w ∘ fun z => z.1.toAdd)).map _).restrict _ = _
  rw [
    ← GoodContact.withDensity_map x.contact (by fun_prop) (show Measurable w from by fun_prop),
    restrict_withDensity measurableSet_Ioi, h, positiveMarginal_zero,
    restrict_withDensity measurableSet_Ioi, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  unfold archMeasure
  congr 1
  funext t
  rw [Pi.mul_apply, mul_comm]
  dsimp [w, archDensity]
  rw [← ENNReal.ofReal_mul (by positivity), show -(1/2)*t = -t/2 by ring]
  simp [div_eq_mul_inv]

lemma archMass_of_marginal
    (h : ∀ (x : PlacePt K) (p : InfinitePlace ℚ), x.rational = p.toPlace →
      (x.contact.map (fun z => z.1.toAdd)).restrict (Ioi 0) = positiveMarginal 0)
    (h0 : ∀ (x : PlacePt K) (p : InfinitePlace ℚ), x.rational = p.toPlace →
      x.contact {z | z.1 = 1} = 0) :
    ArchMass K := by
  intro x p hp
  let t : TimeGroup K → ℝ := fun z => z.1.toAdd
  have ht : Measurable t := by fun_prop
  change x.symContact.map ((fun y => |y|) ∘ t) = _
  rw [← Measure.map_map (by fun_prop) ht, fold_symm, ← marginal x (h x p hp)]
  · rw [Measure.map_apply ht (measurableSet_singleton _)]
    exact withDensity_absolutelyContinuous _ _ (h0 x p hp)
  · rw [Measure.map_map (by fun_prop) ht,
      show Neg.neg ∘ t = t ∘ Inv.inv from rfl, ← Measure.map_map ht (by fun_prop),
      x.symContact_inv]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
