module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# Plotwise evaluation of algebraic forms

* `Form.evalStalk`: evaluate a germ of a smooth form on a plot,
  at a point of its domain.
* `Geo.plotEval`: likewise for a germ of an algebraic form.
  Correspondence with evaluation of `Geo.asForm` and rules
  for computing using the expression in the stalk.
-/

public section
noncomputable section

open AlgebraicGeometry
open TopologicalSpace (Opens)

namespace OAI.NumberTheory.Transcendence

open Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Plots E] [IsSmoothModel E] {t : E}

namespace Analytic.Form

variable {X : Type} [TopologicalSpace X] [Plots X] {U : Opens X}
  {p : E → X} (hp : SmoothAt p t)

private def evalStalkFun (hp : SmoothAt p t) : stalk (p t) → Ext E :=
  germLift (fun _ _ α => α.eval p t)
    (fun _ _ _ hx _ => eval_restr ⟨hp,hx⟩)

private lemma evalStalkFun_germ (hx : p t ∈ U) (α : Form X U) :
    evalStalkFun hp (germ hx α) = evalHom ⟨hp,hx⟩ α := by
  rw [evalStalkFun, germLift_germ, evalHom_apply]

/-- Evaluate a smooth germ on a plot. -/
def evalStalk (hp : SmoothAt p t) : stalk (p t) →ₐ[ℂ] Ext E where
  toFun := evalStalkFun hp
  map_one' := by erw [← map_one (germ (U := ⊤) trivial), evalStalkFun_germ, map_one]
  map_zero' := by erw [← map_zero (germ (U := ⊤) trivial), evalStalkFun_germ, map_zero]
  map_add' a b := by
    obtain ⟨_,_,_,_,rfl,rfl⟩ := germ_surj₂ a b
    simp only [← map_add, evalStalkFun_germ]
  map_mul' a b := by
    obtain ⟨_,_,_,_,rfl,rfl⟩ := germ_surj₂ a b
    simp only [← map_mul, evalStalkFun_germ]
  commutes' c := by erw [← (germ (U := ⊤) trivial).commutes, evalStalkFun_germ, AlgHom.commutes]

lemma evalStalk_germ (hx : p t ∈ U) (α : Form X U) :
    evalStalk hp (germ hx α) = α.eval p t :=
  (evalStalkFun_germ hp hx α).trans (evalHom_apply ..)

lemma evalStalk_raw (hx : p t ∈ U) (α : Form X U) :
    evalStalk hp (α.raw (p t)) = α.eval p t := by
  rw [raw_of_mem _ hx, evalStalk_germ]

end Analytic.Form

namespace Geo

variable {K : Type} [CommRing K] (s : K →+* ℂ) {X : SchFT K}
  {p : E → X.pt (Sp.pt s)} {x : X.pt (Sp.pt s)}
  (hp : SmoothAt p t) (e : p t = x)

/-- Evaluate an algebraic form germ on a plot.
We allow `x` to be propositionally equal to `p t`. -/
@[expose] def plotEval (hp : SmoothAt p t) (e : p t = x) :
    (algDiffStalk x.val.support).cdga →+* Ext E :=
  e ▸ (Form.evalStalk hp).toRingHom.comp (stalkForm s _).f

lemma plotEval_apply (u) :
    plotEval s hp rfl u =
      Form.evalStalk hp ((stalkForm s (p t)).f u) := rfl

lemma eval_asForm {i} (a : ((NΓ K).obj (Opposite.op X)).E i) :
    (asForm s a).eval p t = plotEval s hp e (algFormGerm a x.val.support) := by
  subst x
  rw [plotEval_apply, ← raw_asForm, Form.evalStalk_raw (U := ⊤) hp trivial]

private lemma hol_raw {f : X.X.Raw} (h : X.X.RegAt x.val.support f) :
    ∃ U : Opens (X.pt (Sp.pt s)), x ∈ U ∧ HolOn (fun z : X.pt (Sp.pt s) => z.val.eval f) U :=
  ⟨⟨_, isOpen_regAt⟩, X.π.regAt_eval h, fun _ h => h⟩

lemma plotEval_of (r : X.X.Os x.val.support) :
    plotEval s hp e ((algDiffStalk _).of r) =
      algebraMap ℂ _ (x.val.evalOs r) := by
  subst x
  obtain ⟨f, h, rfl⟩ := X.X.exists_regAt r
  obtain ⟨U,hx,hf⟩ := hol_raw s h
  rw [plotEval_apply, stalkForm_of s hx hf (holizeOs_eval s h),
    Form.evalStalk_germ, Form.eval_ofFun ⟨hp,hx⟩]
  rfl

lemma plotEval_smul (r : X.X.Os x.val.support) (u : (algDiffStalk x.val.support).Forms) :
    plotEval s hp e (r • u) = (x.val.evalOs r) • plotEval s hp e u := by
  rw [Diff.smul_def, map_mul, plotEval_of, Algebra.smul_def]

lemma plotEval_Dx {f : X.X.Raw} (h : X.X.RegAt x.val.support f) :
    plotEval s hp e ((algDiffStalk _).Dx (f x.val.support)) =
      Ext.ι (fderiv ℝ (fun v => (p v).val.eval f) t) := by
  subst x
  obtain ⟨U,hx,hf⟩ := hol_raw s h
  rw [plotEval_apply, stalkForm_Dx s hx hf (holizeOs_eval s h),
    Form.evalStalk_germ, Form.eval_d_ofFun ⟨hp,hx⟩]
  rfl

end Geo
end OAI.NumberTheory.Transcendence
