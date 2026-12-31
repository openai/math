module

public import OAI.NumberTheory.Langlands.Harmonic.KernelUnary
public import OAI.NumberTheory.Langlands.Columns

/-!
# Flow on the time quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands CategoryTheory.Langlands

open HeckeLFunctions.Kernel

variable {K : Type} [Group K] [TopologicalSpace K]
    (H : Harmonic K) {B : OpenSubgroup K} (E : HilbRep (TimeGroup B))
    [FiniteDimensional ℂ E] (d : Fin 3)

/-- The invariant piece presenting descending classes on the time quotient. -/
abbrev timePiece (i : ℤ) :=
  H.invarPiece (fun z => shift (TimeGroup.incl B z)) (fun z => E.ρ z⁻¹) i

omit [FiniteDimensional ℂ E] in
lemma mem_timePiece (i x) :
    x ∈ H.timePiece E i ↔ (H.grE E 1).Homog i x ∧ ∀ z, H.shiftE E z x = x := by
  rw [timePiece, mem_invarPiece, mem_invar]

def orbEquiv : (H.coeff d B E).orbifold ≃L[ℂ] H.timePiece E d.val :=
  .equivOfInverse'
    (((H.feedIn E d).comp (Submodule.subtypeL _)).codRestrict _ (fun x => by
      rw [mem_timePiece]
      refine ⟨H.homog_feedIn E d x.1, fun z => ?_⟩
      change H.shiftE E z (H.feedIn E d x.1) = _
      rw [shiftE_feedIn, (H.coeff d B E).mem_orbifold.mp x.2]
      rfl))
    (((H.feedOut E d).comp (Submodule.subtypeL _)).codRestrict _ (fun x => by
      rw [HilbRep.mem_orbifold]
      intro z
      have h := H.feedOut_shiftE E d z⁻¹ x.1
      rw [((H.mem_timePiece E _ _).mp x.2).2, inv_inv] at h
      exact h.symm))
    (ContinuousLinearMap.ext fun x => Subtype.ext
      ((H.feedIn_out E d _).trans (((H.mem_timePiece E _ _).mp x.2).1.proj_self)))
    (ContinuousLinearMap.ext fun _ => Subtype.ext (H.feedOut_in E d _))

/-- P3 corollary on the time quotient. -/
def timeEquiv (s : ℂ) :
    (H.flow d B E).exponent s ≃L[ℂ] H.timePiece (E.timeTwist s) d.val :=
  (((H.coeff d B E).subexpIso s).trans
    (.ofEq _ _ (H.exponent_eq_orbifold d B E s))).toContinuousLinearEquiv.trans
    (H.orbEquiv (E.timeTwist s) d)

theorem timeEquiv_val (s x) :
    (H.timeEquiv E d s x).val = H.flowIn E d x.val := rfl

variable [IsTopologicalGroup K] [BaireSpace (TimeGroup B)]
open scoped HilbRep
open ContinuousLinearMap

omit [FiniteDimensional ℂ E] in
theorem time_evaluate (s z x y) :
    evaluate E ((E.timeTwist s).ρ z x) ((E.dual.timeTwist (1-s)).ρ z y) =
      timeExp 1 z.1 * evaluate E x y := by
  rw [HilbRep.timeTwist_ρ, HilbRep.timeTwist_ρ, smul_apply, smul_apply,
    map_smul (evaluate E), smul_apply, map_smul, smul_smul]
  have h : E.ρ z⁻¹ (E.ρ z x) = x := by
    change (E.ρ z⁻¹ * E.ρ z) x = _
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  change _ * E.dual.ρ z y (E.ρ z x) = _
  rw [HilbRep.dual_ρ_apply, h, timeExp_apply, timeExp_apply, ← Complex.exp_add,
    ← add_mul, add_sub_cancel, timeExp_apply]
  rfl

/-- Perfectness on complementary time quotient pieces,
coordinatized via `timeEquiv`. The pairing `pairE` is cup and integration. -/
theorem time_perfect (hu : E.Unitary) {n : ℂ} (hn : n ≠ 0) (s : ℂ) :
    AntiUnit.Perfect (fun x y => H.pairE E n
      (H.timeEquiv E d s x).val (H.timeEquiv E.dual d.rev (1-s) y).val) := by
  have hh : (fun x y => H.pairE E n (H.timeEquiv E d s x).val
      (H.timeEquiv E.dual d.rev (1-s) y).val) =
      fun x y => H.pd d B E n x.val.val y.val.val :=
    funext fun _ => funext fun _ => H.pairE_flowIn E n d _ _
  rw [hh]
  exact H.pd_exp d B E hu hn s

end OAI.NumberTheory.Langlands.Harmonic
