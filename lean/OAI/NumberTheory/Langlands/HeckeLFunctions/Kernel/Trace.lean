module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart.Diagonal
import OAI.Analysis.Langlands.AntilinearIsometricInvolutions
import OAI.NumberTheory.Langlands.PTensor.Monoidal
import OAI.NumberTheory.Langlands.SchattenTensor
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# Kernels and trace

Paper 3 §9. Trace-class identification degree by degree, then resulting
diagonal formula under compatibility checks for the geometric operations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open Analysis.Langlands

open Schatten InnerProductSpace PTensor

section degree

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Kernel lemma for one degree: perfect pairing gives trace-class identification,
with action and trace formula on generators. -/
public theorem kernel_equiv (L : F →L[ℂ] E →L[ℂ] ℂ) (h : Function.Bijective L) :
    ∃ e : F ⊗π[ℂ] E ≃L[ℂ] TC ℂ E E,
      (∀ y x a, (e (y ⊗πₜ[ℂ] x)).val a = L y a • x) ∧
      ∀ y x, trace (e (y ⊗πₜ[ℂ] x)).val = L y x := by
  let l : F ≃L[ℂ] StrongDual ℂ E :=
    .ofBijective L (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  obtain ⟨j0, hj⟩ := exists_conjugation ℂ E
  let j : E ≃ₗᵢ⋆[ℂ] E := .ofSurjective j0 hj.surjective
  let g : StrongDual ℂ E ≃ₗᵢ[ℂ] E := (toDual ℂ E).symm.trans j.symm
  let e := (PTensor.congr (l.trans g.toContinuousLinearEquiv) (.refl ℂ E)).trans
    (tc j E).toContinuousLinearEquiv
  refine ⟨e, ?_, ?_⟩ <;> intros <;>
    simp [e, g, l, TC.val_rankOne, rankOne_apply]

end degree

namespace Chart

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {C : Chart U V W}

private theorem off (h : C.Compatible) (d i : Fin 3) (hne : i ≠ d) (a) (t) :
    C.act (C.part i t) (C.r.i d a) = 0 := by
  induction t using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | add _ _ ih jh => rw [map_add, map_add, add_apply, ih, jh, add_zero]
  | tmul y x =>
    rw [part_tmul, h.action, h.unmatched (by simpa using hne.symm), zero_smul]

private theorem one (h : C.Compatible) (d : Fin 3) :
    ∃ e : C.s.gr d.rev ⊗π[ℂ] C.r.gr d ≃L[ℂ] TC ℂ (C.r.gr d) (C.r.gr d),
      (∀ a t, C.act (C.part d t) (C.r.i d a) = C.r.i d ((e t).val a)) ∧
      (∀ t, C.diag (C.part d t) = (-1)^d.val * TC.trace ℂ _ (e t)) := by
  obtain ⟨e, he, he'⟩ := kernel_equiv _ (h.perfect d)
  refine ⟨e, fun a t => ?_, fun t => ?_⟩
  · change _ = C.r.i d (TC.valL ℂ _ _ (e t) a)
    induction t using PTensor.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ih jh =>
      simp only [map_add, add_apply, ih, jh]
    | tmul => rw [part_tmul, h.action, TC.valL_apply, he, map_smul]; rfl
  · induction t using PTensor.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ih jh => simp [ih, jh, mul_add]
    | tmul => rw [part_tmul, h.diagonal, ← TC.trace_val, he']; rfl

public theorem Compatible.diagonalLaw (h : C.Compatible) : C.Diagonal := by
  choose e he hd using one h
  have ha (w) (hw : C.Valid w) (d a) :
      C.act w (C.r.i d a) = C.r.i d ((e d (C.coords w d)).val a) := by
    conv_lhs => rw [← show C.includeK (C.coords w) = w from hw]
    rw [includeK_eq, map_sum, sum_apply,
      Finset.sum_eq_single_of_mem d (Finset.mem_univ _) (fun i _ hn => off h d i hn a _), he]
  have op' (w) (hw : C.Valid w) (d) : C.op w d = (e d (C.coords w d)).val := by
    ext a
    simp [op, ha w hw, h.right.left_inv]
  have stable (w) (hw : C.Valid w) (d a) :
      C.act w (C.r.i d a) = C.r.i d (C.op w d a) := by
    rw [op' w hw, ha w hw]
  refine ⟨h.coords_includeK, stable _, ⟨.piCongrRight e, fun t d => ?_⟩,
    fun {w} hw => ?_, fun {w w'} hw hw' => ⟨h.valid_cube hw hw', fun d => ?_⟩⟩
  · rw [op' _ (h.valid_includeK _), h.coords_includeK]
    rfl
  · conv_lhs => rw [← show C.includeK (C.coords w) = w from hw]
    rw [includeK_eq, map_sum]
    simp [hd, op' w hw]
  · ext a
    change C.r.p d (C.act (C.cube w w') (C.r.i d a)) = C.op w' d (C.op w d a)
    rw [act_cube h, stable _ hw]
    rfl

end Chart

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
