module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# Jacobian charts of a marked spread
-/

noncomputable section
open Function Algebra PreSubmersivePresentation MvPolynomial Matrix

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

variable (W : MarkedSpread)

@[expose] public def equations (i : W.σ) := W.qpoly (W.P.relation i)

public theorem mem_locus {x : W.ι → ℂ} :
    x ∈ W.locus ↔ ∀ i, aeval x (W.equations i) = 0 := by
  simp only [equations, aeval_qpoly]
  constructor
  · rintro ⟨h, rfl⟩ i
    unfold coord
    rw [← comp_aeval, AlgHom.comp_apply, W.P.aeval_val_relation, map_zero]
  · intro h
    have h' : RingHom.ker (aeval (R := W.E) W.P.val) ≤ RingHom.ker (aeval x) := by
      rw [← W.P.ker_eq_ker_aeval_val, ← W.P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    refine ⟨AlgHom.liftOfSurjective _ W.P.aeval_val_surjective _ h', ?_⟩
    funext i
    simpa [coord] using AlgHom.congr_fun
      ((aeval W.P.val).liftOfSurjective_comp W.P.aeval_val_surjective (aeval x) h') (X i)

/-- Bijectivity reduced to the algebraic Jacobian of P. -/
lemma bijective_fderiv_of_det_partialDerivatives_ne_zero {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {R : Type} [CommRing R] [Algebra R ℂ]
    {m : σ → ι} (hm : Injective m)
    [Fintype ↥(Set.range m)ᶜ]
    (p : σ → MvPolynomial ι R)
    (x : ι → ℂ)
    (hJ : (Matrix.of fun i j => aeval x (pderiv (m j) (p i))).det ≠ 0) :
    Bijective (fderiv ℂ
      (fun y => (fun k : ↥(Set.range m)ᶜ => y k.val, fun i => aeval y (p i))) x) := by
  classical
  have hp : DifferentiableAt ℂ (fun y i => aeval y (p i)) x := differentiableAt_pi.mpr fun i =>
    (PolyImplicit.contDiff_aeval (p i) (n := 1)).differentiable (by simp) x
  rw [((hasFDerivAt_pi.mpr fun k : ↥(Set.range m)ᶜ => hasFDerivAt_apply (k : ι) x).prodMk
    hp.hasFDerivAt).fderiv]
  change Bijective (ContinuousLinearMap.toLinearMap _)
  suffices ∀ (L : (ι → ℂ) →ₗ[ℂ] (↥(Set.range m)ᶜ → ℂ) × (σ → ℂ)),
      Injective L → Bijective L by
    apply this
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hc (k : ι) (hk : k ∉ Set.range m) : v k = 0 :=
      congrFun (congrArg Prod.fst hv) ⟨k, hk⟩
    have hd := congrArg Prod.snd hv
    change (fderiv ℂ (fun y i => aeval y (p i)) x).toLinearMap v = 0 at hd
    rw [← LinearMap.toMatrix'_mulVec, PolyImplicit.matrix_fderiv_aeval] at hd
    have hz : v ∘ m = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hJ
      funext j
      refine Eq.trans ?_ (congrFun hd j)
      refine Fintype.sum_of_injective m hm _ _ (fun k hk => ?_) (fun _ => rfl)
      exact mul_eq_zero_of_right _ (hc k hk)
    funext k
    by_cases hk : k ∈ Set.range m
    · obtain ⟨i, rfl⟩ := hk
      exact congrFun hz i
    · exact hc k hk
  -- dimensions
  intro L h
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_compl_set,
    ← Fintype.card_congr (Equiv.ofInjective m hm),
    Nat.sub_add_cancel (Fintype.card_le_of_injective m hm)]

public abbrev Free := ↥(Set.range W.P.map)ᶜ

public theorem bijective_fderiv_chartMap [Fintype W.Free] {x : W.ι → ℂ} (hx : x ∈ W.locus) :
    Bijective (fderiv ℂ
      (fun y => (fun k : W.Free => y k.val, fun i => aeval y (W.equations i))) x) := by
  classical
  simp only [equations, aeval_qpoly]
  apply bijective_fderiv_of_det_partialDerivatives_ne_zero W.P.map_inj
  obtain ⟨h, rfl⟩ := hx
  have u := (W.P.jacobian_isUnit.map h).ne_zero
  rw [jacobian_eq_jacobiMatrix_det, W.P.algebraMap_apply,
      ← AlgHom.comp_apply, comp_aeval, AlgHom.map_det] at u
  rw [← Matrix.det_transpose]
  refine ne_of_eq_of_ne (congrArg Matrix.det ?_) u
  ext i j
  unfold coord
  simp [jacobiMatrix_apply]

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
