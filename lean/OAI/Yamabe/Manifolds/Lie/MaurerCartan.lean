module
public import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
public import OAI.Yamabe.Manifolds.Lie.Tangent
public import OAI.Yamabe.Manifolds.Form.Pullback

namespace OAI

/-!
# Maurer–Cartan equation
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Lie
open scoped LieCharts

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X 2] {s : Set X} {x : X}

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- The left Maurer–Cartan form on `G`. -/
def maurerCartanForm : Form G (Lie G) 1 :=
  fun _ ↦ Alternating.of1 (ContinuousLinearMap.id ℝ (Lie G))

variable {G} {f : X → G}

private theorem exteriorDerivativeWithin_pullForm_maurerCartanForm (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f s x) (v w : E) :
    exteriorDerivativeWithin (fun y ↦ Alternating.of1 (logDerivativeWithin f s y)) s x ![v,w] =
      exteriorDerivative (maurerCartanForm G) (f x) ![logDerivativeWithin f s x v, logDerivativeWithin f s x w] := by
  have hm : (Bundle.forms 1 1).SmoothSectionAt 1 (maurerCartanForm G) (f x) := by
    have h := Bundle.SmoothSectionWithin.alternatingTensors_of1 ((smoothSection_maurerCartanForm G (f x)).of_le (m := 1) le_top)
    exact h
  change exteriorDerivativeWithin (pullFormWithin f s (maurerCartanForm G)) s x ![v,w] = _
  rw [exteriorDerivativeWithin_pullFormWithin_at hx hs hm hf]
  change exteriorDerivative (maurerCartanForm G) (f x) (fun i ↦ logDerivativeWithin f s x (![v,w] i)) = _
  congr 1
  funext i; fin_cases i <;> rfl

section Surface

variable (g : G) (u v : Lie G)

/-- Two-dimensional surface adapted to the given point and tangent vectors. -/
private def surf (z : ℝ × ℝ) : G :=
  g * (exp G (z.2 • v) * exp G (z.1 • u))

private theorem smooth_surf {n : ℕ∞} : Smooth n (surf g u v) :=
  smooth_const.gmul (Smooth.gmul
    (fun _ ↦ SmoothWithin.lie_exp _ (smoothWithin_snd.smul smoothWithin_const))
    (fun _ ↦ SmoothWithin.lie_exp _ (smoothWithin_fst.smul smoothWithin_const)))

private theorem logDerivative_surf (z w : ℝ × ℝ) :
    logDerivative (surf g u v) z w =
      Ad G (exp G (z.1 • -u)) (w.2 • v) + w.1 • u := by
  let e (x : Lie G) (s : ℝ) := exp G (s • x)
  have h (x : Lie G) : Smooth 1 (e x) :=
    fun _ ↦ SmoothWithin.lie_exp _ (smoothWithin_id.smul smoothWithin_const)
  have hv : SmoothAt 1 (e v ∘ Prod.snd) z := (h v).smoothAt.comp smoothAt_snd
  have hu : SmoothAt 1 (e u ∘ Prod.fst) z := (h u).smoothAt.comp smoothAt_fst
  rw [show surf g u v =
      fun z ↦ g * ((e v ∘ Prod.snd) z * (e u ∘ Prod.fst) z) from rfl,
    logDerivative_mul_apply smoothAt_const (hv.gmul hu), logDerivative_mul_apply hv hu]
  unfold logDerivative
  rw [diff_const, diff_comp (h v).smoothAt smoothAt_snd, diff_comp (h u).smoothAt smoothAt_fst, diff_prod1, diff_prod2]
  simp only [zero_apply, map_zero, zero_add, ContinuousLinearMap.comp_apply]
  change Ad G ((exp G (z.1 • u))⁻¹) (logDerivative _ z.2 w.2) + logDerivative _ z.1 w.1 = _
  rw [logDerivative_exp_smul_apply, logDerivative_exp_smul_apply, smul_neg, exp_neg]

private theorem diff_Ad_exp :
    diff (fun z : ℝ × ℝ ↦ Ad G (exp G (z.1 • u)) v) 0 (1, 0) = ad G u v := by
  rw [diff_selfModel]
  let e (s : ℝ) := Ad G (exp G (s • u)) v
  have h : HasDerivAt e (ad G u v) 0 := (Ad G).hasDerivAt_expGL_apply u v
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  change fderiv ℝ (e ∘ L) 0 (1, 0) = _
  rw [(h.hasFDerivAt.comp (𝕜 := ℝ) (f := L) 0 L.hasFDerivAt).fderiv]
  change (1 : ℝ) • ad G u v = _
  rw [one_smul]

variable (G) in
theorem exteriorDerivative_maurerCartanForm :
    exteriorDerivative (maurerCartanForm G) g ![u,v] = - ad G u v := by
  have hu (z : ℝ × ℝ) : logDerivativeWithin (surf g u v) univ z (1, 0) = u := by
    simpa only [zero_smul, one_smul, map_zero, zero_add] using
      logDerivative_surf g u v z (1, 0)
  have hv (z : ℝ × ℝ) :
      logDerivativeWithin (surf g u v) univ z (0, 1) = Ad G (exp G (z.1 • -u)) v := by
    simpa only [zero_smul, one_smul, add_zero] using logDerivative_surf g u v z (0, 1)
  have h := exteriorDerivativeWithin_pullForm_maurerCartanForm (mem_univ _) uniqueDiffOnLeaves_univ (smooth_surf g u v 0) (1, 0) (0, 1)
  have hg : surf g u v 0 = g := by simp [surf]
  rw [hg, hu, hv, Prod.fst_zero, zero_smul, exp_zero, Ad_one_apply] at h
  have hs := SmoothWithin.logDerivativeWithin (n := 1) (smooth_surf g u v 0) (mem_univ _) uniqueDiffOnLeaves_univ
  rw [← h, exteriorDerivativeWithin_of1_apply (mem_univ _) uniqueDiffOnLeaves_univ hs, tangentBundle_self]
  change diff (fun z ↦ logDerivativeWithin (surf g u v) univ z (0, 1)) 0 (1, 0) -
    diff (fun z ↦ logDerivativeWithin (surf g u v) univ z (1, 0)) 0 (0, 1) = _
  simp_rw [hv, hu]
  rw [diff_Ad_exp, diff_const, map_neg]
  simp only [neg_apply, zero_apply, sub_zero]

end Surface

/-- Maurer–Cartan equation. -/
theorem exteriorDerivativeWithin_logDerivativeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f s x) (v w : E) :
    exteriorDerivativeWithin (fun y ↦ Alternating.of1 (logDerivativeWithin f s y)) s x ![v,w] =
      - ad G (logDerivativeWithin f s x v) (logDerivativeWithin f s x w) := by
  rw [exteriorDerivativeWithin_pullForm_maurerCartanForm hx hs hf, exteriorDerivative_maurerCartanForm]

theorem exteriorDerivative_logDerivative (hf : SmoothAt 2 f x) (v w : E) :
    exteriorDerivative (fun y ↦ Alternating.of1 (logDerivative f y)) x ![v,w] = - ad G (logDerivative f x v) (logDerivative f x w) :=
  exteriorDerivativeWithin_logDerivativeWithin (mem_univ _) uniqueDiffOnLeaves_univ hf v w

end Lie
end Yamabe.Manifolds

end

end

end OAI
