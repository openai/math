module

public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.GM.Coeff

/-!
# Regular functions on GL or any subgroup are word matrix coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


open LAG

lemma Shape.regular_act (s : Shape ι J) : Regular ℂ s.act := by
  induction s with
  | trivial => exact regular_const
  | taut => exact regular_id.units_val
  | dual s ih =>
    apply regular_matrix_iff.mpr
    intro i j
    exact (ih.comp regular_id.inv).matrix_elem j i
  | tens s t ih jh =>
    apply regular_matrix_iff.mpr
    intro i j
    exact (ih.matrix_elem i.1 j.1).mul (jh.matrix_elem i.2 j.2)
  | plus s t ih jh =>
    apply regular_matrix_iff.mpr
    rintro (i|i) (j|j)
    · exact ih.matrix_elem i j
    · exact regular_const
    · exact regular_const
    · exact jh.matrix_elem i j

lemma coeff_gl {f : Aˣ → ℂ} (hf : Regular ℂ f) :
    IsCoeff id f :=
  regular_gl_induction (P := IsCoeff id)
    (IsCoeff.const id)
    (IsCoeff.entry id .taut)
    (fun i j => IsCoeff.entry id (.dual .taut) j i)
    (fun _ _ => IsCoeff.add) (fun _ _ => IsCoeff.mul) hf

lemma exists_word_coeff (f : G → ℂ) (hf : Regular ℂ f) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J) (u v : J → ℂ),
      ∀ g : G, f g = u ⬝ᵥ (s.act g.val *ᵥ v) := by
  obtain ⟨F,hF,h⟩ := hf.extend_subtype
  obtain ⟨_,_,_,s,u,v,hv⟩ := coeff_gl hF
  exact ⟨_,_,_,s,u,v,fun g => (h g).symm.trans (hv _)⟩
