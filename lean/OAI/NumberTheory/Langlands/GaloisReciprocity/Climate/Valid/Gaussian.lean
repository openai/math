module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaussianPair

/-!
# Gaussian marginals
-/

public section

open MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid

open EN

variable {S : Static} {C : Climate S} {A B D : Alphabet}
variable (h : C.Valid)
include h

theorem law_embed (x : State C.G A) :
    (C.embed x).law = gaussianReal 0 (pairing x x).toNNReal := by
  rw [← h.pairing_embed x x, Score2.pairing_eq, ← (h.gaussianPair x x).map_fst,
    ((C.embed x).realizes_fst (C.embed x)).law, Score.law_pairGrid]

theorem mean_embed (x : State C.G A) : (C.embed x).mean = 0 := by
  rw [Score.mean, h.law_embed, integral_id_gaussianReal]

theorem gaussianPair_tag (p : Port A D) (q : Port B D) (s t : ℝ) :
    GaussianPair ((C.tag p s).pairLaw (C.tag q t))
      (s ^ 2 * Real.log (Nat.card A)) (t ^ 2 * Real.log (Nat.card B))
      (pairing (C.tag p s) (C.tag q t)) := by
  rw [sq, sq, ← h.pairing_tag p, ← h.pairing_tag q,
    h.tag_eq, h.tag_eq, Score2.pairing_eq, Score2.pairing_eq, Score2.pairing_eq]
  exact h.gaussianPair ..

theorem law_tag (p : Port A B) (t : ℝ) :
    (C.tag p t).law = gaussianReal 0 (t ^ 2 * Real.log (Nat.card A)).toNNReal := by
  rw [sq, ← h.pairing_tag p, h.tag_eq, h.law_embed, h.pairing_embed]

theorem mean_tag (p : Port A B) (t : ℝ) : (C.tag p t).mean = 0 := by
  rw [h.tag_eq, h.mean_embed]

theorem law_thermal (A : Alphabet) (t : ℝ) :
    (C.thermal A t).law = gaussianReal 0 (t ^ 2 * Real.log (Nat.card A)).toNNReal := by
  rw [← tag_refl, h.law_tag]

theorem mean_thermal (A : Alphabet) (t : ℝ) : (C.thermal A t).mean = 0 := h.mean_embed _

theorem pairLaw_tag_of_apart {p : Port A D} {q : Port B D} (hpg : p.Apart q) (s t : ℝ) :
    (C.tag p s).pairLaw (C.tag q t) =
      (gaussianReal 0 (s ^ 2 * Real.log (Nat.card A)).toNNReal).prod
      (gaussianReal 0 (t ^ 2 * Real.log (Nat.card B)).toNNReal) := by
  rw [← h.law_thermal, ← h.law_thermal]
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun a b ↦ ?_⟩
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, Score.law_real_Ici, Score.law_real_Ici,
    tag, tag, Rack.ge_run, Rack.ge_run, S.indep hpg]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
