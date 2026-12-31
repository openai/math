module

public import OAI.NumberTheory.Langlands.Perfect
import OAI.NumberTheory.Langlands.HilbRep.Integrate

/-!
# Field pairing for general coefficients

For arbitrary coefficients the geometric pairing on the invariant spaces
is still perfect; use equivariance upstairs and averaging.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup
open scoped _root_.TensorProduct

namespace HilbRep

open MeasureTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- A compact-invariant perfect pairing restricts to a perfect pairing on invariants. -/
private lemma restrictPerfect (V W : HilbRep (TimeGroup K))
    (e : W ≃L[ℂ] StrongDual ℂ V)
    (he : ∀ k x y, e (W.ρ (1,k) y) (V.ρ (1,k) x) = e y x)
    (p : W.field → StrongDual ℂ V.field)
    (hp : ∀ y x, p y x = e y x) :
    Function.Bijective p := by
  borelize K
  have hi (V : HilbRep (TimeGroup K)) (x : V) :
      Integrable (fun k => V.ρ (1,k⁻¹) x) (haarProb K) :=
    Continuous.integrable_of_hasCompactSupport
      ((V.continuous_ρ x).comp (continuous_const.prodMk continuous_inv))
      (HasCompactSupport.of_compactSpace _)
  have adj (x y) :
      e y (V.fieldProj x) = e (W.fieldProj y) x := by
    let T : W →L[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ x) ∘L e
    change _ = T (W.fieldProj y)
    rw [fieldProj_apply, fieldProj_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hi _ _),
      ← T.integral_comp_comm (hi _ _)]
    rw [← integral_inv_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change e y (V.ρ (1,k⁻¹⁻¹) x) = e (W.ρ (1,k⁻¹) y) x
    rw [← he k⁻¹, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk,
      mul_inv_cancel, one_mul, Prod.mk_one_one, map_one]
    rfl
  have eq (y : W.field) (x) : e y x = p y (V.fieldProj x) := by
    rw [hp, adj, fieldProj_coe]
  constructor
  · intro y z h
    refine Subtype.ext (e.injective (ContinuousLinearMap.ext fun x => ?_))
    rw [eq, eq, h]
  · intro f
    obtain ⟨y, hy⟩ := e.surjective (f.comp V.fieldProj)
    refine ⟨W.fieldProj y, ContinuousLinearMap.ext fun x => ?_⟩
    rw [hp, ← adj, fieldProj_coe, hy, ContinuousLinearMap.comp_apply, fieldProj_coe]

end HilbRep

namespace Harmonic

open CategoryTheory.Langlands

open HilbRep

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  (d : Fin 3) (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

private lemma cupCoeff_compact (k : B) (x y) :
    H.cupCoeff d ((H.grade d).ρ (incl B (1,k)) x) ((H.grade d.rev).ρ (incl B (1,k)) y) =
      H.cupCoeff d x y := by
  have g (i) : (H.grade i).ρ (incl B (1,k)) = (H.base i).ρ (incl B (1,k)) := by
    rw [timeTwist_ρ, show (incl B (1,k)).1 = 1 by rfl, map_one, one_smul]
  rw [g, g, cupCoeff, H.baseD_sc]
  let U : H.base d.rev →ₗᵢ[ℂ] H.base d.rev :=
    ⟨((H.base d.rev).ρ _).toLinearMap, H.base_unitary d.rev (incl B (1,k))⟩
  exact U.inner_map_map _ _

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)] [CompactSpace K]

theorem bijective_of_pd {n : ℂ} (hn : n ≠ 0)
    (p : H.flow d.rev B E.dual → StrongDual ℂ (H.flow d B E))
    (hp : ∀ y x, p y x = H.pd d B E n x.val y.val) :
    Function.Bijective p := by
  obtain ⟨e, he⟩ := (AntiUnit.perfect (H.coeffD d E E.dual E.riesz) hn).2
  change ∀ y x, e y x = H.pd d B E n x y at he
  refine restrictPerfect (H.coeff d B E) (H.coeff d.rev B E.dual)
    e ?_ p (fun y x => (hp y x).trans (he ..).symm)
  intro k x y
  change H.base d ⊗[ℂ] E at x
  induction x with
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add]
  | tmul x v =>
    change H.base d.rev ⊗[ℂ] E.dual at y
    induction y with
    | add _ _ h h' =>
      rw [map_add, map_add, add_apply, h, h', map_add, add_apply]
    | tmul y w =>
      rw [coeff_ρ, coeff_ρ, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
        he, he, pd_tmul, pd_tmul, cupCoeff_compact, dual_ρ_apply,
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl

end Harmonic

end OAI.NumberTheory.Langlands
