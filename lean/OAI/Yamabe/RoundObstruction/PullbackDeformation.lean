module

public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.RoundObstruction.MetricDeformation
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.GaugeActions
import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Solder.Orientation

/-!
# Comparing equations across a diffeomorphism

Align the rotation bundles and deform the source equation to the pullback of the target equation,
preserving orientation and the coercivity bound.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section
noncomputable section

namespace Yamabe

open Set
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X]
  [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Bundle X SO4} {q : Equation X}

/-- Coercivity is invariant under frame change: use the equivariance of the
moment and the isometric actions. -/
lemma Monopole.Equation.Coercive.frame {C : ℝ} {x : X} {Q : Bundle X SO4} {a : X → SO4}
    (hc : q.Coercive C x) : (q.frame P Q a).Coercive C x := by
  let k := SpinGaugeGroup.split (a x)
  have h (v : Spinor) :
      (q.frame P Q a).prescription x (SpinGaugeGroup.pos k v) = SpinGaugeGroup.selfDual k (q.prescription x v) := by
    change SpinGaugeGroup.selfDual k (q.prescription x ((SpinGaugeGroup.pos k).symm (SpinGaugeGroup.pos k v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  intro v
  obtain ⟨v, rfl⟩ := (SpinGaugeGroup.pos k).surjective v
  rw [h, SpinGaugeGroup.moment_pos, SpinGaugeGroup.inner_selfDual, SpinGaugeGroup.norm_pos]
  exact hc v

namespace RoundObstruction.Deformation

private lemma solderForm_invertible (hq : q.RegularBackground P) (x : X) :
    (q.solderForm x).IsInvertible :=
  (hq.solder x trivial).2.self_of_nhdsWithin (mem_insert ..)

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]
  {Y F : Type} [TopologicalSpace Y] [Space Y]
  [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [RegularModel Y ⊤] [FiniteDimensional ℝ F]
  {Q : Bundle Y SO4} {r : Equation Y}

omit [FiniteDimensional ℝ F] in
/-- Deformation to the pullback of a second equation, up to frame change,
maintaining the orientation and uniform coercivity. -/
theorem exists_pullback_deformation (hP : P.Regular ⊤) (hq : q.RegularBackground P)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x)
    (hQ : Q.Regular ⊤) (hr : r.RegularBackground Q)
    (hd : ∃ C : ℝ, 1 ≤ C ∧ ∀ y, r.Coercive C y)
    {e : X → Y} (he : Smooth ⊤ e) (hp : q.solderForm.orient.PreservesOrientation r.solderForm.orient e) :
    ∃ a : X → SO4, (Q.pull e).SmoothBundleMap P ⊤ a ∧
      ∃ f : ℝ → Equation X, Equation.RegularFamily P f ∧
        (∀ t ≤ 0, f t = q) ∧
        (∀ t, 1 ≤ t → f t = (r.pull e).frame (Q.pull e) P a) ∧
        (∀ t, (f t).solderForm.orient = q.solderForm.orient) ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, (f t).Coercive C x := by
  let s := r.pull e
  have hs : s.RegularBackground (Q.pull e) := hr.pull he (fun x ↦ (hp x trivial).isInvertible) hQ
  have ho (x) : s.solderForm.orient x = q.solderForm.orient x := by
    rw [Solder.orient_eq_iff]
    exact ((r.solderForm.pos_orient (solderForm_invertible hr (e x))).comp (hp x trivial)).2
  have hg := hs.metric (hQ.pull he)
  have hv : P.SmoothSolderOn ⊤ (q.solderForm.vary s.metric) univ :=
    fun x hx ↦ (hq.solder x hx).vary (hg x)
  obtain ⟨a, ha, heq⟩ := hs.solder.exists_rotate_eq hv
    (fun x _ ↦ (q.solderForm.metric_vary (solderForm_invertible hq x) (hg x).isGram).symm)
    (fun x _ ↦ (ho x).trans (q.solderForm.orient_vary (solderForm_invertible hq x) (hg x).isGram).symm)
  have ha' : (Q.pull e).SmoothBundleMap P ⊤ a := fun x ↦ ha x trivial
  refine ⟨a, ha', exists_coercive_deformation hP hq hc (hs.frame (hQ.pull he) hP ha') ?_ hg
    (funext fun _ ↦ heq trivial)⟩
  obtain ⟨C, hC, hd⟩ := hd
  have hs' (x) : s.Coercive C x := hd (e x)
  exact ⟨C, hC, fun x ↦ (hs' x).frame⟩

end RoundObstruction.Deformation
end Yamabe

end

end

end OAI
