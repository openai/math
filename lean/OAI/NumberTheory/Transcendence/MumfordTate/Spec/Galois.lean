module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Restriction at an embedding
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Function

variable {K L : Type} [Field K] [Field L] [Algebra K L] {s : K →+* ℂ} {t : L →+* ℂ}


lemma galAt_le (h : t.comp (algebraMap K L) = s) : GalAt t ≤ GalAt s := by
  subst s
  exact fun _ hg x => hg _

lemma exists_extension (s : K →+* ℂ) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : ∃ t : L →+* ℂ, t.comp (algebraMap K L) = s :=
  letI := s.toAlgebra
  let t : L →ₐ[K] ℂ := IsAlgClosed.lift
  ⟨t.toRingHom, RingHom.ext t.commutes⟩


lemma galAt_exists [Algebra.IsAlgebraic K L] (h : t.comp (algebraMap K L) = s)
    (τ : Gal(L/K)) : ∃ σ : GalAt s, ∀ x, σ.val (t x) = t (τ x) := by
  let := s.toAlgebra
  let j : L →ₐ[K] ℂ := { t with commutes' := RingHom.congr_fun h }
  let e := j.equivFieldRange
  obtain ⟨σ, hσ⟩ := Fields.exists_extend ((j.comp τ.toAlgHom).comp e.symm.toAlgHom)
    (by left; rw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos)
  refine ⟨⟨σ.toRingEquiv, σ.commutes⟩, fun x => (hσ (e x)).trans ?_⟩
  change t (τ (e.symm (e x))) = _
  rw [e.symm_apply_apply]

lemma restriction [IsAlgClosure K L] : Restriction s L := by
  refine ⟨exists_extension _ _, fun t h => ?_⟩
  let := s.toAlgebra
  let := t.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq' h.symm
  let f : GalAt s →* Gal(ℂ/K) :=
    { toFun σ := { σ.val with commutes' := σ.property }
      map_one' := rfl
      map_mul' _ _ := rfl }
  let r := (AlgEquiv.restrictNormalHom L).comp f
  have hr σ x : σ.val (t x) = t (r σ x) := ((f σ).restrictNormal_commutes L x).symm
  refine ⟨r, fun τ => ?_, hr⟩
  obtain ⟨σ, hσ⟩ := galAt_exists h τ
  exact ⟨σ, AlgEquiv.ext (fun x => t.injective ((hr σ x).symm.trans (hσ x)))⟩


lemma finiteIndex_galAt [FiniteDimensional K L] (h : t.comp (algebraMap K L) = s) :
    (Subgroup.inclusion (galAt_le h)).range.FiniteIndex := by
  let := s.toAlgebra
  let F (σ : GalAt s) : L →ₐ[K] ℂ :=
    { σ.val.toRingHom.comp t with
      commutes' := fun x => (congrArg σ.val (RingHom.congr_fun h x)).trans (σ.property x) }
  let H := (Subgroup.inclusion (galAt_le h)).range
  have hf : Finite (GalAt s ⧸ H) := by
    obtain ⟨g, hg⟩ := (@QuotientGroup.mk_surjective _ _ H).hasRightInverse
    refine Finite.of_injective (F ∘ g) (fun x y he => ?_)
    rw [← hg x, ← hg y, QuotientGroup.eq]
    suffices ((g x)⁻¹ * g y).val ∈ GalAt t from ⟨⟨_, this⟩, rfl⟩
    intro z
    exact ((g x).val.symm_apply_eq).mpr (DFunLike.congr_fun he.symm z)
  exact ⟨Nat.card_pos.ne'⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
