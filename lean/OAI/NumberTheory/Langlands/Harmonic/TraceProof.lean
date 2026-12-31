module

public import OAI.NumberTheory.Langlands.Harmonic.Act
public import OAI.NumberTheory.Langlands.Harmonic.Criterion
import OAI.NumberTheory.Langlands.SchattenTensor
import OAI.NumberTheory.Langlands.Schatten.TCIdeal

/-!
# Trace-class tensor criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands

open HeckeLFunctions Schatten PTensor InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- The trace kernel lemma for the harmonic symplectic form. -/
theorem mixedTrace : H.MixedTrace := by
  refine ⟨tc H.quat.J.symm _, fun t => ?_⟩
  change TC.valL ℂ H H (tc H.quat.J.symm _ t) = _
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul u v =>
    rw [tc_tmul]
    change (TC.rankOne ℂ v (H.quat.J.symm u)).val = _
    ext x
    rw [TC.val_rankOne,rankOne_apply,mixedAct_tmul,H.quat.omega_swap x u,
      QuatStr.omega_apply,QuatStr.J_symm_apply,inner_neg_left]

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

lemma crossOp_tc :
    ∃ e : E ⊗π[ℝ] F ≃ₗᵢ[ℝ] TC ℝ E F, ∀ t, (e t).val = crossOp t := by
  let j : E ≃ₗᵢ⋆[ℝ] E := LinearIsometryEquiv.refl _ _
  refine ⟨tc j _, fun t => ?_⟩
  change TC.valL ℝ E F (tc j _ t) = _
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul u v =>
    rw [tc_tmul, crossOp_tmul]
    exact TC.val_rankOne ..

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (Q : QuatStr E)

lemma proj_isTraceClass {T : E →L[ℝ] E} (hT : IsTraceClass T) :
    IsTraceClass (Q.proj T) := by
  rw [QuatStr.proj_apply]
  refine IsTraceClass.smul (IsTraceClass.sum fun q _ => ?_) _
  let e := (Q.act q).toContinuousLinearEquiv
  exact (hT.comp e.symm.toContinuousLinearMap).comp_left e.toContinuousLinearMap

lemma exists_crossProj_iff (T : E →L[ℝ] E) :
    (∃ t, crossProj Q t = T) ↔ Q.Commutes T ∧ IsTraceClass T := by
  obtain ⟨e,he⟩ := crossOp_tc (E := E) (F := E)
  constructor
  · rintro ⟨t,rfl⟩
    rw [crossProj_apply, ← he]
    exact ⟨Q.commutes_proj _,proj_isTraceClass Q (TC.isTraceClass _)⟩
  · rintro ⟨hc,ht⟩
    refine ⟨e.symm ht.toTC, ?_⟩
    rw [crossProj_apply, ← he,e.apply_symm_apply]
    exact Q.proj_eq hc

variable [Nontrivial E]

lemma exists_unaryWt {n} (i : Fin n) (c : ℝ) :
    ∃ t, wtT Q t = Weight.unary i c := by
  obtain ⟨x,hx⟩ := exists_norm_eq E zero_le_one
  refine ⟨Tens.single i (c • PSquare.mul ℝ x x), ?_⟩
  rw [wtT_single,map_smul,PSquare.lift_mul]
  · change Weight.unary i (c * ⟪x,x⟫_ℝ) = _
    simp [hx]
  · exact fun a b => real_inner_comm b a

end

theorem tensorCriterion [Nontrivial H] : H.TensorCriterion := by
  intro n w
  simp_rw [← exists_crossProj_iff]
  constructor
  · rintro ⟨t,rfl⟩ p
    rw [wtT_snd]
    exact ⟨_,rfl⟩
  · intro h
    choose t ht using h
    choose u hu using fun i => exists_unaryWt H.quat i (w.1 i)
    refine ⟨(∑ i, u i) + ∑ p, Tens.pair p.i p.j (t p), ?_⟩
    simp only [map_add,map_sum,hu,wtT_pair,ht]
    exact Weight.decomp w

end OAI.NumberTheory.Langlands.Harmonic
