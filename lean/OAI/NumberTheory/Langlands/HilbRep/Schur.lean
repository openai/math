module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Schur's lemma

The commutant of an irreducible unitary representation consists of scalars.

We use continuous functional calculus. If a self-adjoint element of the commutant has
two distinct points in its spectrum, separate them by two nonzero continuous functions
with product zero. This would give zero divisors in the commutant, impossible since
nonzero elements are injective.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {π σ : HilbRep G} {T : π →L[ℂ] π}

lemma Intertwines.adjoint {L : π →L[ℂ] σ} (h : π.Intertwines σ L)
    (hu : π.Unitary) (hs : σ.Unitary) : σ.Intertwines π L.adjoint := by
  intro g y
  apply ext_inner_right ℂ
  intro x
  rw [L.adjoint_inner_left, hu.inner_left, L.adjoint_inner_left, h, hs.inner_left]

lemma intertwines_iff_commute :
    π.Intertwines π T ↔ ∀ g, Commute T (π.ρ g) :=
  ⟨fun h g => ContinuousLinearMap.ext (h g),
    fun h g x => DFunLike.congr_fun (h g).eq x⟩

private lemma cfc_ne_zero (hs : IsSelfAdjoint T) {f : ℝ → ℝ}
    (hf : Continuous f) {x : ℝ} (hx : x ∈ spectrum ℝ T) (hfx : 0 < f x) :
    cfc f T ≠ 0 := by
  intro h
  rw [← cfc_const_zero ℝ T, cfc_eq_cfc_iff_eqOn hs hf.continuousOn continuousOn_const] at h
  exact hfx.ne' (h hx)

private lemma le_spectral (hi : π.Irred) (ht : ∀ g, Commute T (π.ρ g))
    (hs : IsSelfAdjoint T) {x y : ℝ} (hx : x ∈ spectrum ℝ T) (hy : y ∈ spectrum ℝ T) :
    x ≤ y := by
  by_contra! h
  obtain ⟨z, hyz, hzx⟩ := exists_between h
  let f (t : ℝ) := max (t - z) 0
  let g (t : ℝ) := max (z - t) 0
  have hf : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  have hg : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hinter : π.Intertwines π ⇑(cfc f T) :=
    intertwines_iff_commute.mpr fun k => (ht k).cfc_real f
  have hinj := hinter.injective hi (cfc_ne_zero hs hf hx
    ((sub_pos.mpr hzx).trans_le (le_max_left ..)))
  have hfg : (fun t => f t * g t) = fun _ => 0 := by
    ext t
    rcases le_total t z with h | h
    · simp only [f, max_eq_right (sub_nonpos.mpr h), zero_mul]
    · simp only [g, max_eq_right (sub_nonpos.mpr h), mul_zero]
  have hm : cfc f T * cfc g T = 0 := by
    rw [← cfc_mul f g T hf.continuousOn hg.continuousOn, hfg, cfc_const_zero]
  apply cfc_ne_zero hs hg hy ((sub_pos.mpr hyz).trans_le (le_max_left ..))
  refine ContinuousLinearMap.ext fun v => hinj ?_
  rw [zero_apply, map_zero]
  exact DFunLike.congr_fun hm v

private lemma scalar_selfadjoint (hi : π.Irred) (hs : IsSelfAdjoint T)
    (ht : ∀ g, Commute T (π.ρ g)) : ∃ c : ℂ, T = c • 1 := by
  have := hi.nontrivial
  obtain ⟨x, hx⟩ : (spectrum ℝ T).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty T hs
  have h : spectrum ℝ T ⊆ {x} := fun y hy =>
    le_antisymm (le_spectral hi ht hs hy hx) (le_spectral hi ht hs hx hy)
  have he := CFC.eq_algebraMap_of_spectrum_subset_singleton T x h hs
  exact ⟨x, he.trans (Algebra.algebraMap_eq_smul_one x)⟩

theorem Intertwines.exists_scalar (ht : π.Intertwines π T)
    (hu : π.Unitary) (hi : π.Irred) : ∃ c : ℂ, T = c • 1 := by
  have ht' : ∀ g, Commute (star T) (π.ρ g) :=
    intertwines_iff_commute.mp (ht.adjoint hu hu)
  rw [intertwines_iff_commute] at ht
  obtain ⟨a, ha⟩ := scalar_selfadjoint hi (realPart T).property (fun g => by
    rw [realPart_apply_coe]
    exact ((ht g).add_left (ht' g)).smul_left _)
  obtain ⟨b, hb⟩ := scalar_selfadjoint hi (imaginaryPart T).property (fun g => by
    rw [imaginaryPart_apply_coe]
    exact (((ht g).sub_left (ht' g)).smul_left _).smul_left _)
  refine ⟨a + Complex.I * b, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart T, ha, hb, add_smul, mul_smul]

end OAI.NumberTheory.Langlands.HilbRep
