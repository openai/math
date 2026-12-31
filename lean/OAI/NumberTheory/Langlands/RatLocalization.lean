module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.ClosureHom.Inversion
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PeriodReindexing

/-!
# Localization from ℚ on abstract period properties

There is a lift to ℚp matching the finite-place APIs, so geometric
representations restrict to DR-admissible ones with matching labels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

theorem surjective_pClosure_rat (v : FinPlace ℚ) (h : (resChar v.Comp).val = p) :
    Function.Surjective (pClosure v.Comp p h).base := by
  have e : (pClosure v.Comp p h).base.comp (algebraMap ℚ ℚ_[p]) =
      algebraMap ℚ v.Comp := Subsingleton.elim _ _
  exact fun x => v.toPlace.denseRange.induction_on x
    (isometry_pClosure _ _ _).isClosedEmbedding.isClosed_range
    (fun q => ⟨_, DFunLike.congr_fun e q⟩)

namespace FRep

variable [PeriodRings]

private lemma label_at (X : FRep (QpBar p) (AbsGal ℚ)) (v : FinPlace ℚ)
    (h : (resChar v.Comp).val = p)
    (τ : fixedBase (pGal v.Comp p h) →ₐ[ℚ_[p]] QpBar p) :
    (X.loc v).htLabels (pGal v.Comp p h) τ = X.ht (algebraMap ℚ (QpBar p)) := by
  obtain ⟨σ, rfl⟩ :=
    ((pClosure _ _ h).labelEquiv (isometry_pClosure _ _ h)).surjective τ
  exact (X.ht_local v σ).symm.trans (congrArg X.ht (Subsingleton.elim ..))

set_option backward.isDefEq.respectTransparency.types false in
variable (p) in
/-- There is a lift to ℚp with localization matching the finite-place
definitions. -/
theorem exists_rat_localization :
    ∃ i : ClosureHom ℚ ℚ_[p], ∀ X : FRep (QpBar p) (AbsGal ℚ),
      (X.Geometric → (X.galRes i).DRAdmissible (.id _)) ∧
      ∀ τ, (X.galRes i).htLabels (.id _) τ = X.ht (algebraMap ℚ (QpBar p)) := by
  let v := FinPlace.ratEquiv.symm ⟨p, Fact.out⟩
  have h : (resChar v.Comp).val = p := by simp [v, FinPlace.resChar_comp]
  let c := pClosure _ _ h
  have hs := surjective_pClosure_rat _ h
  have hj : Function.Surjective (pGal _ _ h) := (c.bijective_galMap hs).surjective
  obtain ⟨d, hd, -⟩ := c.exists_inverse hs
  let i := d.comp v.loc
  refine ⟨i, fun X => ?_⟩
  have e : (X.galRes i).comp (pGal _ _ h) = X.loc v := by
    change (X.galRes (d.comp v.loc)).galRes c = _
    rw [galRes_galRes, ← ClosureHom.comp_assoc, hd, ClosureHom.id_comp]
    rfl
  constructor
  · intro hg
    rw [← DRAdmissible_comp_of_surjective hj, e]
    exact (hg.loc v).dRAdmissible h
  · intro τ
    have t := range_htLabels_comp_of_surjective hj (X.galRes i) (.id _)
    rw [e] at t
    obtain ⟨τ', eq⟩ := Set.ext_iff.mp t _ |>.mpr (Set.mem_range_self τ)
    exact eq.symm.trans (label_at _ _ h τ')

end FRep
end OAI.NumberTheory.Langlands
