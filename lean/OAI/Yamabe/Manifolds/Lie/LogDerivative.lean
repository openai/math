module
public import OAI.Yamabe.Manifolds.Lie.Model
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Manifolds.Differentiate.Attributes

namespace OAI

/-!
# Left logarithmic derivative

The leafwise differential in left-translation charts gives the logarithmic
derivative and its chain rule.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

namespace Lie

open scoped LieCharts

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem logDerivative_eq_fderiv (f : E → G) (x : E) :
    logDerivative f x = fderiv ℝ (fun y ↦ log G ((f x)⁻¹ * f y)) x := by
  have h : leafTargetOn x univ = univ := by
    apply eq_univ_of_forall
    exact fun y ↦ ⟨y, ⟨⟨rfl, rfl⟩, mem_univ _⟩, rfl⟩
  rw [logDerivative, diff, diffWithin, h, fderivWithin_univ]
  rfl

variable (G)

theorem logDerivative_exp_zero : logDerivative (exp G) 0 = ContinuousLinearMap.id ℝ (Lie G) := by
  rw [logDerivative_eq_fderiv]
  simp_rw [exp_zero, inv_one, one_mul]
  have h : (fun y ↦ log G (exp G y)) =ᶠ[𝓝 0] id := log_exp_ee G
  rw [h.fderiv_eq, fderiv_id]

theorem logDerivative_exp_smul_apply (x : Lie G) (t v : ℝ) :
    logDerivative (fun s : ℝ ↦ exp G (s • x)) t v = v • x := by
  rw [logDerivative_eq_fderiv]
  let L : ℝ →L[ℝ] Lie G := ContinuousLinearMap.toSpanSingleton ℝ x
  have he : (fun s : ℝ ↦ log G ((exp G (t • x))⁻¹ * exp G (s • x))) =ᶠ[𝓝 t]
      (fun s ↦ L s - L t) := by
    have h : Tendsto (fun s ↦ L (s - t)) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun s ↦ L (s - t)) := by fun_prop
      simpa only [sub_self, map_zero] using hc.tendsto t
    filter_upwards [h.eventually (log_exp_ee G)] with s hs
    rw [← map_sub, ← hs]
    congr 1
    rw [inv_mul_eq_iff_eq_mul]
    change _ = _ * exp G ((s - t) • x)
    rw [← exp_add_smul, add_sub_cancel]
  rw [he.fderiv_eq, (L.hasFDerivAt.sub_const _).fderiv]
  rfl

end Normed

theorem logDerivative_mul_right (a x : G) :
    logDerivative (fun y ↦ y * a) x = (Ad G (a⁻¹)).toContinuousLinearMap := by
  rw [logDerivative_eq, ← SmoothGroupHom.dLie_conj, SmoothGroupHom.dLie]
  simp only [SmoothGroupHom.conj_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem logDerivative_mul_prod (a b : G) (u v : Lie G) :
    logDerivative (fun z : G × G ↦ z.1 * z.2) (a, b) (u, v) = Ad G (b⁻¹) u + v := by
  let m := fun z : G × G ↦ z.1 * z.2
  have hm : Smooth 1 m := smooth_fst.gmul smooth_snd
  have hu := (diff_left (hm (a, b))).symm.trans (logDerivative_mul_right b a)
  have hv := (diff_right (hm (a, b))).symm.trans (logDerivative_mul_left a b)
  rw [show (u, v) = (u, 0) + (0, v) by simp, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hu u) (DFunLike.congr_fun hv v)

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X 1] {s : Set X} {x : X} {f g : X → G}

theorem logDerivativeWithin_mul_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : E) :
    logDerivativeWithin (fun y ↦ f y * g y) s x v =
      Ad G ((g x)⁻¹) (logDerivativeWithin f s x v) + logDerivativeWithin g s x v := by
  let m := fun z : G × G ↦ z.1 * z.2
  have hm : Smooth 1 m := smooth_fst.gmul smooth_snd
  change diffWithin (m ∘ fun y ↦ (f y, g y)) s x v = _
  rw [diffWithin_comp_smoothAt hx hs hm.smoothAt (hf.prodMk hg), diffWithin_prodMk hx hs hf hg]
  exact logDerivative_mul_prod _ _ _ _

theorem logDerivativeWithin_mul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) :
    logDerivativeWithin (fun y ↦ f y * g y) s x =
      (Ad G ((g x)⁻¹)).toContinuousLinearMap ∘L logDerivativeWithin f s x + logDerivativeWithin g s x :=
  DFunLike.ext _ _ (logDerivativeWithin_mul_apply hx hs hf hg)

theorem logDerivativeWithin_hom (p : G →G H) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) :
    logDerivativeWithin (fun y ↦ p (f y)) s x = p.dLie ∘L logDerivativeWithin f s x := by
  rw [← logDerivative_eq_dLie p (f x)]
  exact diffWithin_comp_smoothAt hx hs (p.smooth.of_le le_top).smoothAt hf

theorem logDerivativeWithin_hom_apply (p : G →G H) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    logDerivativeWithin (fun y ↦ p (f y)) s x v = p.dLie (logDerivativeWithin f s x v) :=
  DFunLike.congr_fun (logDerivativeWithin_hom p hx hs hf) v

theorem logDerivativeWithin_inv (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) :
    logDerivativeWithin (fun y ↦ (f y)⁻¹) s x = -((Ad G (f x)).toContinuousLinearMap ∘L logDerivativeWithin f s x) := by
  have h := (logDerivativeWithin_mul hx hs hf hf.ginv).symm
  simp only [mul_inv_cancel, inv_inv] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, h]
  exact diffWithin_const ..

theorem logDerivativeWithin_inv_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    logDerivativeWithin (fun y ↦ (f y)⁻¹) s x v = -(Ad G (f x) (logDerivativeWithin f s x v)) :=
  DFunLike.congr_fun (logDerivativeWithin_inv hx hs hf) v

theorem logDerivativeWithin_exp_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {u : X → Lie G}
    (hu : SmoothWithin 1 u s x) (v : E) :
    logDerivativeWithin (fun y ↦ exp G (u y)) s x v =
      logDerivative (exp G) (u x) (diffWithin u s x v) :=
  DFunLike.congr_fun (diffWithin_comp_smoothAt hx hs ((smooth_exp G).of_le le_top).smoothAt hu) v

theorem logDerivative_mul_apply (hf : SmoothAt 1 f x) (hg : SmoothAt 1 g x) (v : E) :
    logDerivative (fun y ↦ f y * g y) x v =
      Ad G ((g x)⁻¹) (logDerivative f x v) + logDerivative g x v :=
  logDerivativeWithin_mul_apply (mem_univ _) uniqueDiffOnLeaves_univ hf hg v

theorem logDerivative_mul (hf : SmoothAt 1 f x) (hg : SmoothAt 1 g x) :
    logDerivative (fun y ↦ f y * g y) x =
      (Ad G ((g x)⁻¹)).toContinuousLinearMap ∘L logDerivative f x + logDerivative g x :=
  logDerivativeWithin_mul (mem_univ _) uniqueDiffOnLeaves_univ hf hg

theorem logDerivative_hom (p : G →G H) (hf : SmoothAt 1 f x) :
    logDerivative (fun y ↦ p (f y)) x = p.dLie ∘L logDerivative f x :=
  logDerivativeWithin_hom p (mem_univ _) uniqueDiffOnLeaves_univ hf

theorem logDerivative_hom_apply (p : G →G H) (hf : SmoothAt 1 f x) (v : E) :
    logDerivative (fun y ↦ p (f y)) x v = p.dLie (logDerivative f x v) :=
  logDerivativeWithin_hom_apply p (mem_univ _) uniqueDiffOnLeaves_univ hf v

theorem logDerivative_inv (hf : SmoothAt 1 f x) :
    logDerivative (fun y ↦ (f y)⁻¹) x = -((Ad G (f x)).toContinuousLinearMap ∘L logDerivative f x) :=
  logDerivativeWithin_inv (mem_univ _) uniqueDiffOnLeaves_univ hf

theorem logDerivative_inv_apply (hf : SmoothAt 1 f x) (v : E) :
    logDerivative (fun y ↦ (f y)⁻¹) x v = -(Ad G (f x) (logDerivative f x v)) :=
  logDerivativeWithin_inv_apply (mem_univ _) uniqueDiffOnLeaves_univ hf v

attribute [dy_abbrev] logDerivativeWithin logDerivative
attribute [dy] logDerivativeWithin_mul_apply logDerivativeWithin_inv_apply logDerivativeWithin_hom_apply
attribute [dy 1100] logDerivative_mul_apply logDerivative_inv_apply logDerivative_hom_apply logDerivative_exp_smul_apply

end Lie
end Yamabe.Manifolds

end

end

end OAI
