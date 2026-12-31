module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Diff

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Phase

/-! A system of difference equations whose symbols collectively
exclude all nonzero frequencies has only polynomial solutions among
continuous functions of polynomial growth. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}

variable {J I : Type} [Fintype J] [Fintype I] {f : J → E → ℂ}

@[expose] def Solves (f : J → E → ℂ) (a : I → E) (B : I → Matrix J J ℂ) : Prop :=
  ∀ x k, ∑ i, ∑ j, B i k j * f j (x + a i) = 0

@[expose] def symbol (a : I → E) (B : I → Matrix J J ℂ) (ξ : E) : Matrix J J ℂ :=
  ∑ i, (𝐞 (inner ℝ ξ (a i)) : ℂ) • B i

@[expose] def Separates [DecidableEq J] (I : Type) [Fintype I] (f : J → E → ℂ) : Prop :=
  ∀ ξ : E, ξ ≠ 0 → ∃ (a : I → E) (B : I → Matrix J J ℂ),
    Solves f a B ∧ (symbol a B ξ).det ≠ 0

section

variable {A : Type} [CommRing A]

private def ann (L : J → A →+ ℂ) : Ideal A where
  carrier := {b | ∀ j x, L j (b * x) = 0}
  zero_mem' := by simp
  add_mem' := fun {b c} hb hc j x ↦ by rw [add_mul, map_add, hb j, hc j, add_zero]
  smul_mem' := fun a b hb j x ↦ by rw [smul_eq_mul, mul_comm a b, mul_assoc]; exact hb j _

private lemma det_ann [DecidableEq J] (L : J → A →+ ℂ) (M : Matrix J J A)
    (h : ∀ k x, ∑ j, L j (M k j * x) = 0) : M.det ∈ ann L := by
  intro l x
  calc
    _ = ∑ j, L j ((M.adjugate * M) l j * x) := by
      simp [Matrix.adjugate_mul, Matrix.one_apply, apply_ite]
    _ = ∑ j, ∑ k, L j (M k j * (M.adjugate l k * x)) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, map_sum]
      simp only [mul_assoc, mul_left_comm]
    _ = 0 := by rw [Finset.sum_comm]; simp [h]

end

private def sym (a : I → E) (B : I → Matrix J J ℂ) : Matrix J J (smooth E) :=
  Matrix.of (fun k j ↦ ∑ i, B i k j • phase (a i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ev_det [DecidableEq J] (a : I → E) (B : I → Matrix J J ℂ) (ξ : E) :
    ev ξ (sym a B).det = (symbol a B ξ).det := by
  rw [AlgHom.map_det]
  congr 1
  ext k j
  change ev ξ (sym a B k j) = _
  simp [sym, symbol, Matrix.sum_apply, ev_phase, mul_comm]

variable {a : I → E} {B : I → Matrix J J ℂ}

private lemma pair_eq (hf : ∀ j, Growth (f j) d) (h : Solves f a B) (θ : 𝓢(E, ℂ))
    (t : E) (k : J) :
    ∑ i, ∑ j, B i k j * (hf j).pair (t + a i) θ = 0 := by
  have hg (i : I) (j : J) : Integrable
      (fun x ↦ B i k j * (f j (t + a i + x) * 𝓕 θ x)) :=
    ((hf j).integrable ..).const_mul _
  simp only [Growth.pair_apply, ← integral_const_mul,
    ← integral_finsetSum Finset.univ (fun j _ ↦ hg _ j)]
  rw [← integral_finsetSum]
  · have he (x : E) : ∑ i, ∑ j, B i k j * f j (t + a i + x) = 0 := by
      simp_rw [add_right_comm t (a _) x]
      exact h _ k
    simp only [← mul_assoc, ← Finset.sum_mul, he, zero_mul, integral_zero]
  · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hg i j

private lemma row (hf : ∀ j, Growth (f j) d) (h : Solves f a B)
    {φ : 𝓢(E, ℂ)} (hc : HasCompactSupport φ) (t : E) (k : J) (ψ : smooth E) :
    ∑ j, (hf j).pair t (test hc (sym a B k j * ψ)) = 0 := by
  simp only [sym, Matrix.of_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    pair_phase, smul_eq_mul]
  rw [Finset.sum_comm]
  exact pair_eq hf h _ _ _

variable [DecidableEq J]

lemma Separates.focus (h : Separates I f) (hf : ∀ j, Growth (f j) d) (j : J) :
    Focus (f j) := by
  intro φ hc hz t
  let L (k : J) := (((hf k).pair t).comp (test hc)).toAddMonoidHom
  have htop : ann L = ⊤ := by
    apply ideal_top _ hc
    · intro b hb k ψ
      change (hf k).pair t (test hc (b * ψ)) = 0
      have : test hc (b * ψ) = 0 := by
        ext ξ
        by_cases hξ : ξ ∈ tsupport φ
        · simp [test_apply, hb ξ hξ]
        · simp [test_apply, image_eq_zero_of_notMem_tsupport hξ]
      rw [this, map_zero]
    · intro ξ hξ
      have hne : ξ ≠ 0 := by
        rintro rfl
        exact notMem_tsupport_iff_eventuallyEq.mpr hz hξ
      obtain ⟨a,B,hsol,hdet⟩ := h ξ hne
      refine ⟨(sym a B).det, det_ann L _ (row hf hsol hc t), ?_⟩
      rwa [ev_det]
  have h1 : 1 ∈ ann L := by simp [htop]
  have h2 : (hf j).pair t (test hc (1 * 1)) = 0 := h1 j 1
  rwa [one_mul, test_one, Growth.pair_apply] at h2

omit [MeasurableSpace E] [BorelSpace E] in
theorem Separates.vanish (h : Separates I f) (hf : ∀ j, Growth (f j) d) (j : J) (s : E) :
    (diff s)^[d+1] (f j) = 0 := by
  borelize E
  exact (h.focus hf j).vanish (hf j) s

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
