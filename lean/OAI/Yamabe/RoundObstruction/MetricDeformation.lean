module

public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.QuarticBoundsDef
public import OAI.Yamabe.Manifolds.IsGram.Orientation
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.MaximumBounds
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Smooth deformation between coercive monopole equations, with a uniform coercivity bound and fixed
orientation.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.RoundObstruction.Deformation

open Set Filter
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X]
  [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X ⊤] [FiniteDimensional ℝ E]
  {P : Bundle X SO4} {q : Equation X} {g : Riemannian X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
/-- Smoothness of the connection interpolation: passage to local potentials
is affine. -/
private lemma affine {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {P : Bundle X G} {A B : ℝ → Connection X G} {s : Set X} {t : ℝ} {x : X}
    (ha : P.ConnectionFamilyWithin ⊤ A s t x) (hb : P.ConnectionFamilyWithin ⊤ B s t x)
    {w : ℝ → ℝ} (hw : Smooth ⊤ w) :
    P.ConnectionFamilyWithin ⊤ (fun t x ↦ A t x + w t • (B t x - A t x)) s t x := by
  unfold Bundle.ConnectionFamilyWithin at *
  refine (ha.add ((hb.sub ha).smul (hw.comp_smoothWithin smoothWithin_fst))).congr_of_eventuallyEq_insert ?_
  refine Eventually.of_forall fun z ↦ ?_
  dsimp only [Bundle.potentialWithin, Bundle.gaugeWithin]
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_sub, add_sub_add_right_eq_sub]
  exact add_right_comm ..

private def interpolate (q r : Equation X) (w : ℝ → ℝ)
    (θ : ℝ → Solder X E4) (t : ℝ) : Equation X where
  solderForm := θ t
  rotationConnection x := q.rotationConnection x + w t • (r.rotationConnection x - q.rotationConnection x)
  prescription x := (1 - w t) • q.prescription x + w t • r.prescription x

omit [FiniteDimensional ℝ E] in
private lemma regularFamily_interpolate (hP : P.Regular ⊤)
    {r : Equation X} (hq : q.RegularBackground P) (hr : r.RegularBackground P)
    {w : ℝ → ℝ} (hw : Smooth ⊤ w)
    {θ : ℝ → Solder X E4} (hθ : P.SolderFamily ⊤ θ) :
    Equation.RegularFamily P (interpolate q r w θ) := by
  have hqf := hq.regularFamily_aux (T := ℝ) hP
  have hrf := hr.regularFamily_aux (T := ℝ) hP
  have hs : SmoothOn ⊤ (fun z : ℝ × X ↦ w z.1) (Prod.snd ⁻¹' (univ : Set X)) :=
    (hw.comp smooth_fst).smoothOn
  constructor
  · exact fun t x _ ↦ hθ t x
  · exact fun t x h ↦ affine (hqf.alpha t x h) (hrf.alpha t x h) hw
  · exact (hqf.prescription.smul (smoothOn_const.sub hs)).add (hrf.prescription.smul hs)

/-- Deformation to a compatible second equation, maintaining the orientation and
uniform coercivity. -/
theorem exists_coercive_deformation (hP : P.Regular ⊤) (hq : q.RegularBackground P)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x)
    {r : Equation X} (hr : r.RegularBackground P)
    (hd : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, r.Coercive C x)
    (hg : g.SmoothMetric ⊤) (heq : r.solderForm = q.solderForm.vary g) :
    ∃ f : ℝ → Equation X, Equation.RegularFamily P f ∧
      (∀ t ≤ 0, f t = q) ∧
      (∀ t, 1 ≤ t → f t = r) ∧
      (∀ t, (f t).solderForm.orient = q.solderForm.orient) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, (f t).Coercive C x := by
  let w := Real.smoothTransition
  have hw : Smooth ⊤ w := .of_contDiff Real.smoothTransition.contDiff
  have hb (t : ℝ) : w t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hi (x : X) : (q.solderForm x).IsInvertible :=
    (hq.solder x trivial).2.self_of_nhdsWithin (mem_insert ..)
  let m (t : ℝ) : Riemannian X := (1 - w t) • q.metric + w t • g
  let θ (t : ℝ) := q.solderForm.vary (m t)
  have hm : Riemannian.MetricFamily ⊤ m := by
    intro t x
    have hs : SmoothWithin ⊤ Prod.snd (Prod.snd ⁻¹' (univ : Set X)) (t, x) := smoothWithin_snd
    exact (((hq.metric hP x).comp (f := Prod.snd) (y := (t, x)) hs (mapsTo_univ _ _)).mix
      ((hg x).comp (f := Prod.snd) (y := (t, x)) hs (mapsTo_univ _ _))
      (hw.comp_smoothWithin smoothWithin_fst) (Eventually.of_forall fun _ ↦ hb _) :)
  refine ⟨interpolate q r w θ, regularFamily_interpolate hP hq hr hw ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    exact ((hq.regularFamily_aux hP).solder t x trivial).vary (hm t x)
  · intro t ht
    have hz : w t = 0 := Real.smoothTransition.zero_of_nonpos ht
    have he : m t = q.metric := by simp [m, hz]
    refine Equation.ext ?_ (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · change q.solderForm.vary (m t) = q.solderForm
      rw [he]
      exact funext fun x ↦ q.solderForm.vary_metric (hi x)
    · simp [interpolate, hz]
    · simp [interpolate, hz]
  · intro t ht
    have ho : w t = 1 := Real.smoothTransition.one_of_one_le ht
    have he : m t = g := by simp [m, ho]
    refine Equation.ext ?_ (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · change q.solderForm.vary (m t) = r.solderForm
      rw [he, heq]
    · simp [interpolate, ho]
    · simp [interpolate, ho]
  · intro t
    exact funext fun x ↦ q.solderForm.orient_vary (hi x) (hm t x).isGram
  · obtain ⟨C, hC, hc⟩ := hc
    obtain ⟨D, hD, hd⟩ := hd
    refine ⟨max C D, le_max_of_le_left hC, fun t x ↦ ?_⟩
    -- Take the maximum coercivity cost of the two endpoints and use convexity.
    exact ((hc x).mono hC (le_max_left ..)).mix
      ((hd x).mono hD (le_max_right ..)) (hb t) (fun _ ↦ rfl)

/-- Deformation to the ordinary equation for metric g, maintaining the orientation
and uniform coercivity. -/
theorem exists_deformation (hP : P.Regular ⊤) (hq : q.RegularBackground P)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x)
    (hg : g.SmoothMetric ⊤) :
    ∃ f : ℝ → Equation X, Equation.RegularFamily P f ∧
      (∀ t ≤ 0, f t = q) ∧
      (∀ t, 1 ≤ t → f t = Equation.ordinary P (q.solderForm.vary g)) ∧
      (∀ t, (f t).solderForm.orient = q.solderForm.orient) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, (f t).Coercive C x := by
  let r := Equation.ordinary P (q.solderForm.vary g)
  have hr : r.RegularBackground P := Equation.good_ordinary hP (fun x ↦ (hq.solder x trivial).vary (hg x))
  exact exists_coercive_deformation hP hq hc hr
    ⟨_, Equation.one_le_momentBound, fun _ ↦ Equation.coercive_moment rfl⟩ hg rfl

end Yamabe.RoundObstruction.Deformation

end

end

end OAI
