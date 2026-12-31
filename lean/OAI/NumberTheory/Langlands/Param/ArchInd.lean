module

public import OAI.NumberTheory.Langlands.ArchMap
import OAI.NumberTheory.Langlands.ArchFactors

/-!
# Induction at archimedean places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open ArchBlock LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
  (P : Param (LocalWeil K)) (Q : Param (LocalWeil L))
  (f : ClosureHom K L) (hf : Continuous f.base)

section

variable (d : absDegree K = absDegree L)
include d

theorem comp_ind_arch_map :
    (Q.ind (LocalWeil.map f hf)).comp (LocalWeil.map f hf) = Q :=
  Q.comp_ind_of_surjective (goodInd_localWeil_map f hf) (surjective_arch_map f hf d)

theorem weights_ind_map_same (σ : L →+* ℂ) (hσ : Continuous σ) :
    (Q.ind (LocalWeil.map f hf)).weights (σ.comp f.base) = Q.weights σ := by
  rw [← weights_comp_map _ f hf _ hσ, comp_ind_arch_map Q f hf d]

theorem char_j_ind_map_same :
    (Q.ind (LocalWeil.map f hf)).char (j K) = Q.char (j L) := by
  rw [← map_arch_j f hf d]
  exact congrArg (fun A => Param.char A (j L)) (comp_ind_arch_map Q f hf d)

theorem archBlocks_ind_map_id (he : f.archTwist = RingHom.id ℂ) :
    (Q.ind (LocalWeil.map f hf)).archBlocks = Q.archBlocks := by
  rw [← archBlocks_comp_map_id _ f hf d he, comp_ind_arch_map Q f hf d]

theorem archBlocks_ind_map_star (he : f.archTwist = starRingEnd ℂ) :
    (Q.ind (LocalWeil.map f hf)).archBlocks = Q.archBlocks.map ArchBlock.mirror := by
  have e := archBlocks_comp_map_star (Q.ind (LocalWeil.map f hf)) f hf d he
  rw [comp_ind_arch_map Q f hf d] at e
  rw [e]
  simp

theorem archEps_ind_map_same :
    (Q.ind (LocalWeil.map f hf)).archEps = Q.archEps := by
  rw [← archEps_comp_map_same _ f hf d, comp_ind_arch_map Q f hf d]

end

section

variable (hr : absDegree K = 1) (hc : absDegree L = 2)
include hr hc

theorem ind_map_complex :
    Q.ind (LocalWeil.map f hf) = (Q.comp (ofComplex L)).ind (ofComplex K) := by
  have hu := goodInd_localWeil_map f hf
  have hl := goodInd_ofComplex L
  nth_rw 1 [← Q.ind_comp_of_surjective hl (surjective_ofComplex hc)]
  rw [ind_trans _ hl hu]
  rcases f.archTwist_or hf with he | he
  · congr 1
    ext z
    exact map_id_ofComplex f hf he z
  · symm
    apply ind_conj _ (goodInd_ofComplex K) (hu.comp hl) (j K)
    intro z
    change LocalWeil.map f hf (ofComplex L z) * _ = _
    rw [map_star_ofComplex f hf he, j_mul_ofComplex hr]

theorem char_j_ind_map_complex : (Q.ind (LocalWeil.map f hf)).char (j K) = 0 := by
  rw [ind_map_complex Q f hf hr hc]
  simpa using char_ind_ofComplex_neg (Q.comp (ofComplex L)) hr 1

private theorem weights_ind_map_complex_aux :
    (Q.ind (LocalWeil.map f hf)).weights (archEmb K) =
      Q.weights (archEmb L) + (Q.weights (archEmb L)).map flipWeight := by
  rw [weights_eq_iff, complexIn_archEmb, ind_map_complex Q f hf hr hc,
    comp_ind_ofComplex_real _ hr, comp_ofComplex]
  simp [comp_weightParam_star]

theorem weights_ind_map_complex (σ : L →+* ℂ) (hσ : Continuous σ) :
    (Q.ind (LocalWeil.map f hf)).weights (σ.comp f.base) =
      Q.weights σ + Q.weights ((starRingEnd ℂ).comp σ) := by
  rw [eq_archEmb_of_real hr (σ.comp f.base) (hσ.comp hf),
    weights_ind_map_complex_aux Q f hf hr hc, weights_conj _ _ hσ]
  rcases eq_archEmb_or_conj _ hσ with rfl | rfl
  · rfl
  · simp [weights_conj_archEmb, add_comm]

private theorem factors_ind_complex_block (m : ℤ) (s : ℂ) :
    let A := (complex m s).param L
    let B := A.ind (LocalWeil.map f hf)
    B.shifts = A.shifts ∧
      B.archEps = (Units.mk0 Complex.I Complex.I_ne_zero) ^ A.dim * A.archEps := by
  dsimp only
  have d : (complex m s).degree = absDegree L := hc.symm
  rw [ind_map_complex _ f hf hr hc, comp_param_complex hc, shifts_param d,
    archEps_param d, dim_param d]
  by_cases hm : m = 0
  · subst m
    have h₀ : (real 0 s).degree = absDegree K := hr.symm
    have h₁ : (real 1 s).degree = absDegree K := hr.symm
    rw [ind_real hr, shifts_add, archEps_add, shifts_param h₀, shifts_param h₁,
      archEps_param h₀, archEps_param h₁]
    simp [ArchBlock.shifts, eps, iPow, ArchBlock.dim]
  · have h : (plane ⟨m.natAbs, Int.natAbs_pos.mpr hm⟩ s).degree = absDegree K := hr.symm
    rw [ind_plane_of_ne_zero hr _ hm, shifts_param h, archEps_param h]
    simp [ArchBlock.shifts, eps, iPow, ArchBlock.dim, pow_succ']

private theorem factors_ind_complex :
    (Q.ind (LocalWeil.map f hf)).shifts = Q.shifts ∧
      (Q.ind (LocalWeil.map f hf)).archEps =
        (Units.mk0 Complex.I Complex.I_ne_zero) ^ Q.dim * Q.archEps := by
  induction Q using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [ind_add, shifts_add, shifts_add, archEps_add, archEps_add, dim_add,
      h₁.1, h₁.2, h₂.1, h₂.2, pow_add]
    exact ⟨rfl, mul_mul_mul_comm ..⟩
  | block b hd =>
    cases b
    · simp [ArchBlock.degree, hc] at hd
    · simp [ArchBlock.degree, hc] at hd
    · exact factors_ind_complex_block f hf hr hc _ _

theorem archEps_ind_map_complex :
    (Q.ind (LocalWeil.map f hf)).archEps =
      (Units.mk0 Complex.I Complex.I_ne_zero) ^ Q.dim * Q.archEps :=
  (factors_ind_complex Q f hf hr hc).2

end

theorem shifts_ind_map :
    (Q.ind (LocalWeil.map f hf)).shifts = Q.shifts := by
  rcases arch_case_map f hf with d | ⟨hr, hc⟩
  · rw [← shifts_comp_map_same _ f hf d, comp_ind_arch_map Q f hf d]
  · exact (factors_ind_complex Q f hf hr hc).1

theorem archEps_ind_map :
    (Q.ind (LocalWeil.map f hf)).archEps =
      ((1 : Param (LocalWeil L)).ind (LocalWeil.map f hf)).archEps ^ Q.dim * Q.archEps := by
  rcases arch_case_map f hf with d | ⟨hr, hc⟩
  · simp [archEps_ind_map_same _ f hf d]
  · simp [archEps_ind_map_complex _ f hf hr hc]

end OAI.NumberTheory.Langlands.Param
