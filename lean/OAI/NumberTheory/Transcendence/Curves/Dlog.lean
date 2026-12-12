module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# The period of dlog

Computes the comparison on the multiplicative group, in absolute degree one
and on classes relative to marked points, evaluated along exponential paths.
-/

open CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.Gm

noncomputable section

variable {k : Type} [Field k] (s : k →+* ℂ)
local notation "α" => SFT.dlog (Gm k) (coord k)

private def ray (z : ℂ) (t : ℝ) := (ptEquiv (Sp.pt s)).symm (cexp (z * t))

private lemma smooth_ray (z : ℂ) (t : ℝ) : SmoothAt (ray s z) t := by
  refine (regAt_ptEquiv_symm (Sp.pt s) _).comp
    (f := fun u : ℝ => cexp (z * u)) (regAt_complexUnits_iff.mpr ?_)
  exact smoothAt_iff.mpr (Filter.Eventually.of_forall fun u => by
    change ContDiffAt ℝ _ (fun t : ℝ => Complex.exp (z * Complex.ofRealCLM t)) u
    fun_prop)

private lemma ray_eq (z : ℂ) (t : ℝ) (x : (Gm k).pt (Sp.pt s))
    (h : (ptEquiv (Sp.pt s) x : ℂ) = Complex.exp (z * t)) :
    ray s z t = x :=
  (ptEquiv (Sp.pt s)).symm_apply_eq.mpr (Units.ext h.symm)

private lemma eval_ray (z : ℂ) (t : ℝ) :
    Ext.eval (fun _ : Fin 1 => (1 : ℝ)) ((asForm s α).eval (ray s z) t) = z := by
  have e (u : ℝ) :
      (ray s z u).1.evalΓ (coord k).val = Complex.exp (z * u) :=
    congrArg Units.val ((ptEquiv (Sp.pt s)).apply_symm_apply (cexp (z * u)))
  have hd : HasDerivAt
      ((fun x : (Gm k).pt (Sp.pt s) => x.1.evalΓ (coord k).val) ∘ ray s z)
      (Complex.exp (z * t) * z) t := by
    simp only [Function.comp_def, e]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).cexp
  have ht : Tests ⊤ (ray s z) t := ⟨smooth_ray .., trivial⟩
  erw [asForm_dlog, Form.eval_dlog _ _ ht, map_smul, Ext.eval_ι, ← toSpanSingleton_deriv,
    hd.deriv, e, smul_eq_mul]
  simp

variable [Geo.Comparison]

public lemma relValue_period_pairForm {Y : SchFT k} [Smooth Y.π]
    {f : Y ⟶ Gm k} (h : PairFormCycle (i := 1) f α 0)
    {x y : Y.pt (Sp.pt s)}
    (p : Path (f.an (Sp.pt s) x) (f.an (Sp.pt s) y))
    (z : ℂ) (hp : ∀ t : unitInterval, (ptEquiv (Sp.pt s) (p t) : ℂ) = Complex.exp (z * (t : ℝ))) :
    relValue (f.an (Sp.pt s)) p
      (pairB (Sp.pt s) ℂ 1 f ((pair f).period s 1 (pairForm f 1 α 0))) = z := by
  rw [relValue_of_integral (asForm_closed s h.1) (h.pull_asForm s)
    (relRestrictSmooth_period_pairForm s h) p
    (F := ray s z) (fun _ _ => smooth_ray ..) (fun t => ray_eq s z _ _ (hp t)), map_zero]
  simp [eval_ray]

private lemma absValue :
    hbEquiv (Sp.pt s) ℂ ((single (Gm k)).period s 1 (dlogD k)) = tatePeriod := by
  have h := (Gm k).cycle_dlog (coord k)
  refine (loopValue_of_integral (asForm_closed s h)
    (restrictSmooth_period_formsD s h) (loop (Sp.pt s))
    (F := ray s tatePeriod) (fun _ _ => smooth_ray ..)
    (fun t => ray_eq s _ _ _ (evalΓ_loop ..))).trans ?_
  simp [eval_ray]

end
end AlgebraicGeometry.Gm

public theorem OAI.NumberTheory.Transcendence.GmPeriodDlog.assemblyStep [Geo.Comparison] : GmPeriodDlog :=
  ⟨fun s => AlgebraicGeometry.Gm.absValue s⟩
