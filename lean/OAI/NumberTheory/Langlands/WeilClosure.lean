module

public import OAI.NumberTheory.Langlands.WeilFormula.WeilAPI
import OAI.NumberTheory.Langlands.WeilResidues
import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.EulerData.Inversion
import OAI.NumberTheory.Langlands.IsWeilTest.InvertsWeil
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.LFuncLogDeriv

/-!
# Closure for WeilFormula
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open EulerData Complex Filter MeasureTheory
open scoped ComplexConjugate Real

private lemma hasIntegral_conj {f : ℝ → ℂ} {a : ℂ} (h : HasIntegralValue volume f a) :
    HasIntegralValue volume (fun t ↦ conj (f t)) (conj a) :=
  ⟨conjCLE.toContinuousLinearMap.integrable_comp h.1, by rw [integral_conj, h.2]⟩

attribute [local instance] hadamard EulerData.inversion

public theorem weilFormula : WeilFormula where
  formula {F} _ _ {D} hc {_} he hq {h} ht := by
    obtain ⟨b, hb⟩ := hc.exists_strip he
    obtain ⟨σ, ⟨hr, hl⟩, hσ⟩ :=
      (((Inversion.half hc ht).and (Inversion.half hc ht.comp_neg.conj)).and
        (eventually_ge_atTop (b + 1))).exists
    rw [trace, neg_add, ← sub_eq_add_neg]
    refine hq.residue_sum (1/2) (fun z hz ↦ ?_) (fun _ _ ↦ ht.laplaceIntegrable _)
      (ht.inverts_vertical σ) (ht.inverts_vertical (-σ)) (ht.decay_rpow _) (ht.decay_rpow _) ?_ ?_
    · obtain ⟨hz₁, hz₂⟩ := hb z hz
      simp; constructor <;> linarith
    · exact (hr.const_mul (-1)).congr (fun t ↦ by ring) (by ring)
    · refine (hasIntegral_conj hl).congr (fun t ↦ ?_) (by simp [map_ofNat])
      rw [laplace_conj, laplace_comp_neg, he.logDeriv_eq]
      simp [map_ofNat]
      ring_nf

end OAI.NumberTheory.Langlands
