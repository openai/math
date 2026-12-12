module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagOperators
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.Specialization

/-!
# Coefficientwise reduction of the polynomial model

Transport a model over a sequence of lifts to its residue field by reducing the
coefficients. A uniform degree bound ensures that reduction commutes with the
algebraic constructions of the model.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LocalJets RZ

variable {ι F : Type*} {u : Ultrafilter ι} [Field F] {s : Polylogarithm.Shape}

/-- Coefficientwise reduction. -/
def ModelReducesTo (p : Place (UltraGerm u ℂ) F) (H : ι → s.Lifts ℂ) (h : s.Lifts F) : Prop :=
  ∀ o j, MapsPolySeq p (fun i => H i o j) (h o j)

namespace ModelReducesTo

variable {p : Place (UltraGerm u ℂ) F} {H : ι → s.Lifts ℂ} {h : s.Lifts F}

lemma exists_of_mem (hl : ∀ i, s.Low (H i))
    (hc : ∀ o j d, seqGerm u (fun i => (H i o j).coeff d) ∈ p.dom) :
    ∃ h, ModelReducesTo p H h := by
  choose h hh using fun o j => MapsPolySeq.of_mem (fun i => (hl i o j).le) (hc o j)
  exact ⟨h, hh⟩

lemma low (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i)) : s.Low h := by
  intro o j
  refine (Nat.le_sub_one_iff_lt (s.level_pos j)).mp ?_
  exact (hm o j).totalDegree (fun i => Nat.le_sub_one_of_lt (hl i o j))

lemma zero (hz : ∀ o j d, MapsSeq p (fun i => (H i o j).coeff d) 0) : ModelReducesTo p H 0 := by
  intro o j d
  simpa [AddMonoidAlgebra.coeff_zero] using hz o j d

lemma lift (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i)) :
    ∃ h₀ : s.Lifts (sequenceRing p), H = (fun i => s.mapLifts (sequenceEval p i) h₀) ∧
      h = s.mapLifts (sequenceResidue p) h₀ := by
  choose h₀ _ ha hb using fun o j => (hm o j).lift (fun i => (hl i o j).le)
  exact ⟨h₀, funext fun i => funext fun o => funext fun j => congrFun (ha o j) i,
    funext fun o => funext fun j => hb o j⟩

variable {v : ι → s.Q → ℂ} {ℓ : s.Q → F}

lemma model (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i))
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.model (v i) (H i)).val)) (s.model ℓ h).val := by
  obtain ⟨v₀, rfl, rfl⟩ := MapsSeq.lift_family hv
  obtain ⟨h₀, rfl, rfl⟩ := hm.lift hl
  simp only [← s.map_model]
  exact maps_matrixResidue p (s.model v₀ h₀).val

lemma coor (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i))
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.model (v i) (H i))⁻¹.val)) (s.model ℓ h)⁻¹.val := by
  obtain ⟨v₀, rfl, rfl⟩ := MapsSeq.lift_family hv
  obtain ⟨h₀, rfl, rfl⟩ := hm.lift hl
  simp only [← s.map_model]
  exact maps_matrixResidue p (s.model v₀ h₀)⁻¹.val

lemma flag {c : ι → s.Code} (hm : ModelReducesTo p (fun i => s.lifts (c i) (v i)) h)
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.flag (c i) (v i))⁻¹.val)) (s.model ℓ h)⁻¹.val :=
  hm.coor (fun i => s.low_lifts (c i) (v i)) hv

end ModelReducesTo
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
