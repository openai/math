module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.AlgebraicGeometry.Langlands.CFF.Frame
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectBranch

/-!
# Evaluation in perfected frame algebras
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open AlgebraicGeometry.Langlands

variable {G : Ground} (F : FieldOver G) (D : CFF.FunctionField G.k)
  {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (Γ : CFF.Frame F.K U A)

private def evalOrdinary : CFF.affine (U : Set D.Places) →ₐ[G.k] (F.perf A).B :=
  let f : A →ₐ[F.K] (F.perf A).B := Ban.of F.K A
  { f.toRingHom.comp Γ.eval with
    commutes' := by
      intro x
      change f (Γ.eval _) = _
      rw [Γ.commutes, f.commutes, ← IsScalarTower.algebraMap_apply] }

/-- Evaluation on regular functions (through a larger pole set). -/
def evalReg (h : T ⊆ U) : D.reg T →ₐ[G.k] (F.perf A).B :=
  (D.liftReg G.p (evalOrdinary F D Γ)).comp
    (Subalgebra.inclusion (fun _ hx w hw => hx w (fun e => hw (h e))))

variable (h : T ⊆ U)

lemma eval_evalReg (z : A →ₐ[F.K] F.K) (x : D.reg T) :
    (F.eval z).app (F.evalReg D Γ h x) = D.eval (Γ.branch z) x := by
  let f := D.liftReg G.p (evalOrdinary F D Γ)
  have e : ((F.eval z).app.restrictScalars G.k).comp f =
      D.evalReg (Γ.branch z) (Γ.valid z) := by
    apply D.homReg_ext G.p
    intro y
    rw [AlgHom.comp_apply, D.liftReg_incl, D.evalReg_apply]
    exact (Ban.eval_of ..).trans ((Γ.eval_branch z y).trans (D.eval_incl ..).symm)
  let x' : D.reg U := ⟨x, fun w hw => x.2 w (fun k => hw (h k))⟩
  exact (DFunLike.congr_fun e x').trans (D.evalReg_apply ..)

lemma evalReg_incl (x : CFF.affine (U : Set D.Places)) :
    F.evalReg D Γ (T := U) le_rfl (D.inclReg _ x) = (Ban.of F.K A (Γ.eval x)) :=
  D.liftReg_incl G.p (evalOrdinary F D Γ) x

lemma evalReg_restrict {V : Finset D.Places} (k : V ⊆ U) (x : D.reg T) (y : D.reg V)
    (he : (x : D.Generic) = y) :
    F.evalReg D Γ h x = F.evalReg D Γ k y :=
  Ban.ext fun z => by
    change (F.eval z).app _ = (F.eval z).app _
    rw [eval_evalReg, eval_evalReg, he]

variable {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

lemma evalReg_pull (f : A →ₐ[F.K] B) (x : D.reg T) :
    F.evalReg D (Γ.pull f) h x = (F.mapPerf f).app (F.evalReg D Γ h x) := by
  refine Ban.ext fun z => ?_
  change (F.eval z).app _ = ((F.eval z).comp (F.mapPerf f)).app _
  rw [eval_mapPerf, eval_evalReg, eval_evalReg]
  rfl

/-- Uniform pole estimate, only needs the bounds on the original legs. -/
lemma norm_evalReg_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (short : ∀ z : A →ₐ[F.K] F.K, ∀ w ∈ T, Γ.leg w (Berk.pt z) ≤ r)
    (x : D.reg T) (hx : ∀ w ∈ T, -c ≤ (D.ord w x : ℝ)) :
    ‖F.evalReg D Γ h x‖ ≤ Real.exp (r*c) := by
  apply (Ban.norm_le_iff (Real.exp_pos _).le).mpr
  intro z
  change ‖(F.eval z).app _‖ ≤ _
  rw [eval_evalReg]
  set b := Γ.branch z
  by_cases hw : b.w ∈ T
  · by_cases hx' : (x : D.Generic) = 0
    · rw [hx', D.eval_zero, norm_zero]
      exact (Real.exp_pos _).le
    have hp := Γ.valid z (h hw)
    have hleg : -Real.log b.paramNorm ≤ r := by
      simpa [Γ.leg_pt (h hw), b, CFF.Branch.length] using short z b.w hw
    rw [D.norm_eval _ hx', Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ Real.log b.paramNorm * (-c) :=
        mul_le_mul_of_nonpos_left (hx _ hw) (Real.log_nonpos hp.le b.paramNorm_lt_one.le)
      _ = -Real.log b.paramNorm * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hleg hc
  · rw [D.eval_of_mem b (x.2 _ hw)]
    exact (D.norm_evalLocal_le_one ..).trans (Real.one_le_exp (mul_nonneg hr hc))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver
