module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalApproximation
public import OAI.Analysis.UltrametricMatrix
import OAI.Analysis.BoundedBasis

/-!
# Bases for bounded sets over a p-adic field

A bounded set spanning a finite-dimensional nonarchimedean space has
a basis from the set with uniformly bounded coordinate functionals.
Approximation gives measurement rows integral away from p.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open ProductFormula Bornology

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

open IsUltrametricDist

/-- Measurements relative to a set of atoms S. -/
public structure MeasurementBasis (S : Set (I → ℂ_[p])) where
  J : Type
  [ft : Fintype J]
  card : Fintype.card J ≤ Fintype.card I
  row : J → I → ℂ
  good j i : row j i ∈ away p
  z : PadicAlgEquiv p → J → I → ℂ_[p]
  mem σ j : z σ j ∈ S
  near (σ : PadicAlgEquiv p) : OAI.Analysis.IsNearDiagonal (fun j k => (σ ∘ row j) ⬝ᵥ z σ k)
  expand σ : ∀ y ∈ S, ∃ c : J → ℂ_[p], (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • z σ j = y

attribute [instance] MeasurementBasis.ft

variable {S : Set (I → ℂ_[p])}

public lemma MeasurementBasis.cost (d : MeasurementBasis S) (σ : PadicAlgEquiv p) (j : d.J) {y} (hy : y ∈ S) :
    ‖(σ ∘ d.row j) ⬝ᵥ y‖ ≤ 2 := by
  obtain ⟨c,hc,rfl⟩ := d.expand σ _ hy
  rw [dotProduct_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun k _ => ?_
  rw [dotProduct_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((d.near σ).norm_entry_le_one _ _)).trans (hc k)

public lemma MeasurementBasis.nonempty (d : MeasurementBasis S) (σ : PadicAlgEquiv p) {y} (hy : y ∈ S) (hne : y ≠ 0) :
    Nonempty d.J := by
  obtain ⟨c,_,rfl⟩ := d.expand σ _ hy
  by_contra! hempty
  exact hne (by simp)

public lemma exists_measurementBasis (π : PadicAlgEquiv p) (hb : IsBounded S)
    (stable : ∀ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) → ∀ y ∈ S, g ∘ y ∈ S) :
    Nonempty (MeasurementBasis S) := by
  obtain ⟨K,_,_,card,x,hx,dual,expands⟩ := OAI.Analysis.exists_spanning_family_norm_coeff_le_two hb
  rw [Module.finrank_fintype_fun_eq_card] at card
  let U := {r : K × I → ℂ_[p] | ∀ j k, ‖(fun i => r (j,i)) ⬝ᵥ x k -
    (if j = k then 1 else 0)‖ < 1}
  have ho : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      isOpen_lt ?_ continuous_const
    unfold dotProduct
    fun_prop
  have hu : U.Nonempty := by
    choose r hr using dual
    exact ⟨fun a => r a.1 a.2, fun j k => by simp [hr]⟩
  obtain ⟨R, hR, good, conj⟩ := approximate π U ho hu
  choose g hg act using conj
  refine ⟨⟨K, card, (fun j i => R (j,i)), (fun j i => good _),
    (fun σ j => g σ ∘ x j), (fun σ j => stable _ (hg σ) _ (hx j)), ?_, ?_⟩⟩
  · intro σ
    have eq (j k) :
        ‖(σ ∘ (fun i => R (j,i))) ⬝ᵥ (g σ ∘ x k)‖ =
          ‖(fun i => (π ∘ R) (j,i)) ⬝ᵥ x k‖ := by
      rw [← hg σ ((fun i => _) ⬝ᵥ x k)]
      simp only [dotProduct, Function.comp_apply, act σ, map_sum, map_mul]
    constructor
    · intro j
      have h := hR j j
      rw [ite_eq_left rfl, sub_eq_add_neg] at h
      have un : ‖-(1 : ℂ_[p])‖ = 1 := by simp
      rw [eq, ← un]
      exact norm_eq_of_add_norm_lt_max (h.trans_le (un.ge.trans (le_max_right _ _)))
    · intro j k ne
      rw [eq]
      simpa only [ite_eq_right ne, sub_zero] using hR j k
  · intro σ y hy
    have sym (z) : ‖(g σ).symm z‖ = ‖z‖ := by rw [← hg σ, AlgEquiv.apply_symm_apply]
    obtain ⟨c,hc,eq⟩ := expands _ (stable _ sym _ hy)
    refine ⟨g σ ∘ c, fun j => (hg σ _).le.trans (hc j), ?_⟩
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Function.comp_apply, AlgEquiv.apply_symm_apply] using congrArg (g σ) (congrFun eq i)

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
