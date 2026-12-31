module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

/-! Ideal of smooth functions containing vanishing ideal of a compact set. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open scoped ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def smooth : Subalgebra ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := show ContDiff ℝ ∞ (fun _ : E ↦ c) from contDiff_const
  add_mem' := by
    intro f g hf hg
    exact ContDiff.add (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  mul_mem' := by
    intro f g hf hg
    exact ContDiff.mul (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)

variable {E}

@[expose] def ev (x : E) : smooth E →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) x).comp (smooth E).val

lemma contDiff_ev (f : smooth E) : ContDiff ℝ ∞ (fun x ↦ ev x f) := f.property

private lemma unit (f : smooth E) (h : ∀ x, ev x f ≠ 0) : IsUnit f := by
  rw [isUnit_iff_exists_inv]
  refine ⟨⟨_, (contDiff_ev f).inv h⟩, ?_⟩
  apply Subtype.ext; funext x; exact mul_inv_cancel₀ (h x)

private def bar (f : smooth E) : smooth E :=
  ⟨_, Complex.conjCLE.contDiff.comp (contDiff_ev f)⟩

private lemma no_common_zero (I : Ideal (smooth E)) (s : Finset I)
    (h : ∀ x, ∃ f ∈ s, ev x f.val ≠ 0) : I = ⊤ := by
  apply I.eq_top_of_isUnit_mem (x := ∑ f ∈ s, f.val * bar f.val)
  · exact I.sum_mem fun f _ ↦ Ideal.mul_mem_right _ I f.property
  apply unit
  intro x
  have hbar (f : smooth E) : ev x (bar f) = (starRingEnd ℂ) (ev x f) := rfl
  simp only [map_sum, map_mul, hbar, Complex.mul_conj, ← Complex.ofReal_sum, Ne,
    Complex.ofReal_eq_zero]
  obtain ⟨f,hf,hf'⟩ := h x
  exact ne_of_gt (Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨f,hf,Complex.normSq_pos.mpr hf'⟩)

lemma ideal_top [FiniteDimensional ℝ E] (I : Ideal (smooth E)) {K : Set E}
    (hK : IsCompact K)
    (h0 : ∀ f, (∀ x ∈ K, ev x f = 0) → f ∈ I)
    (h : ∀ x ∈ K, ∃ f ∈ I, ev x f ≠ 0) : I = ⊤ := by
  classical
  let U (f : I) := {x | ev x f.val ≠ 0}
  have hu (f : I) : IsOpen (U f) :=
    (isClosed_eq (contDiff_ev _).continuous continuous_const).isOpen_compl
  have hc : K ⊆ ⋃ f, U f := by
    intro x hx
    obtain ⟨f,hf,hf'⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨⟨f,hf⟩,hf'⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hu hc
  obtain ⟨g,hg,hg',-⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  let G : smooth E := ⟨_, Complex.ofRealCLM.contDiff.comp hg'⟩
  have he (x : E) : ev x G ≠ 0 ↔ x ∉ K := by
    change (g x : ℂ) ≠ 0 ↔ x ∈ Kᶜ
    rw [← hg, Function.mem_support, Ne, Complex.ofReal_eq_zero]
  let F : I := ⟨G, h0 G (fun x hx ↦ not_ne_iff.mp fun hx' ↦ (he x).mp hx' hx)⟩
  apply no_common_zero I (insert F s)
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hf,hf'⟩ := Set.mem_iUnion.mp hf
    exact ⟨f, Finset.mem_insert_of_mem hf, hf'⟩
  · exact ⟨F, Finset.mem_insert_self .., (he x).mpr hx⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
