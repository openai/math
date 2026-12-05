module

public import OAI.Yamabe.Manifolds.Alternating.Forms
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

namespace OAI

public section

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

namespace Yamabe.Manifolds.Alternating

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

open ContinuousAlternatingMap

private def uncurry :
    (E →L[ℝ] Alternating E V n) →L[ℝ] Alternating E V (n+1) :=
  ((n : ℝ) + 1)⁻¹ • alternatizeUncurryFinCLM ℝ E V

private lemma uncurry_curry (a : Alternating E V (n+1)) :
    uncurry a.curryLeft = a := by
  rw [uncurry, _root_.smul_apply, alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  exact inv_smul_smul₀ (by positivity) _

private lemma pullL_succ (f : E →L[ℝ] F) :
    (pullL f : Alternating F V (n+1) →L[ℝ] Alternating E V (n+1)) =
      uncurry ∘L (ContinuousLinearMap.compL ℝ E (Alternating F V n) (Alternating E V n) (pullL f)) ∘L
      (ContinuousLinearMap.compL ℝ E F (Alternating F V n)).flip f ∘L
      (curryLeftLI (𝕜 := ℝ) (E := F) (F := V) (n := n)).toContinuousLinearMap := by
  ext1 a
  change pull f a = uncurry (pullL f ∘L a.curryLeft ∘L f)
  refine (uncurry_curry _).symm.trans (congrArg uncurry ?_)
  ext1 x
  exact curryLeft_compContinuousLinearMap a f x

theorem contDiff_pullL {k : WithTop ℕ∞} :
    ContDiff ℝ k (pullL : (E →L[ℝ] F) → Alternating F V n →L[ℝ] Alternating E V n) := by
  induction n with
  | zero =>
    have (f : E →L[ℝ] F) : pullL (n := 0) (V := V) f = pullL 0 := by
      ext a v
      exact congrArg a (Subsingleton.elim ..)
    rw [funext this]
    exact contDiff_const
  | succ n ih =>
    rw [show pullL = _ from funext (pullL_succ (E:=E) (F:=F) (V:=V) (n:=n))]
    have h₁ : ContDiff ℝ k
        (fun f : E →L[ℝ] F =>
          ContinuousLinearMap.compL ℝ E (Alternating F V n) (Alternating E V n) (pullL f)) :=
      (ContinuousLinearMap.compL ℝ E (Alternating F V n) (Alternating E V n)).contDiff.comp ih
    have h₂ := (ContinuousLinearMap.compL ℝ E F (Alternating F V n)).flip.contDiff (n := k)
    have h₃ : ContDiff ℝ k (fun _ : E →L[ℝ] F =>
        (curryLeftLI (𝕜 := ℝ) (E := F) (F := V) (n := n)).toContinuousLinearMap) := contDiff_const
    have h₀ : ContDiff ℝ k (fun _ : E →L[ℝ] F =>
        uncurry (E:=E) (V:=V) (n:=n)) := contDiff_const
    exact h₀.clm_comp (h₁.clm_comp (h₂.clm_comp h₃))

theorem contDiff_pull {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry (pull : (E →L[ℝ] F) → Alternating F V n → Alternating E V n)) := by
  change ContDiff ℝ k (fun z : (E →L[ℝ] F) × Alternating F V n => pullL z.1 z.2)
  apply ContDiff.clm_apply
  · exact (contDiff_pullL (E:=E) (F:=F) (V:=V) (n:=n)).comp contDiff_fst
  exact contDiff_snd

end Yamabe.Manifolds.Alternating

end

end

end OAI
