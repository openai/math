module

public import OAI.Yamabe.Manifolds.Currying
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

namespace OAI

/-!
Smooth currying into the Banach space of continuous functions on
a compact set.
-/

public section

open Topology Filter Function Set
open scoped ContDiff

noncomputable section
namespace Yamabe.Manifolds

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transpose a compact family of operators. -/
def curryOperator : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := E) (G := C(K, F))
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    ({ toFun := fun f =>
        { toFun := fun x => ⟨fun k => f k x, f.continuous.clm_apply continuous_const⟩
          map_add' := by intro x y; ext k; exact map_add (f k) x y
          map_smul' := by intro r x; ext k; exact map_smul (f k) r x }
       map_add' := by intros; ext; rfl
       map_smul' := by intros; ext; rfl } : C(K, E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K, F))
    1 fun (f : C(K, E →L[ℝ] F)) (x : E) => by
      rw [one_mul]
      refine (ContinuousMap.norm_le (_ : C(K, F))
        (mul_nonneg (norm_nonneg f) (norm_nonneg x))).mpr fun k => ?_
      exact ((f k).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm k) (norm_nonneg _))

@[simp] theorem curryOperator_apply (f : C(K, E →L[ℝ] F)) (x : E) (k : K) :
    curryOperator f x k = f k x := by rfl

theorem hasFDerivWithinAt_curry {s : Set E} {x} (hs : Convex ℝ s) (hx : x ∈ s)
    {f : E → C(K, F)} {f' : E → C(K, E →L[ℝ] F)}
    (hd : ∀ k y, y ∈ s → HasFDerivWithinAt (fun z => f z k) (f' y k) s y)
    (hc : ContinuousWithinAt f' s x) :
    HasFDerivWithinAt f (curryOperator (f' x)) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨r, hr, hb⟩ := (Metric.continuousWithinAt_iff (f := f')).mp hc _ he
  have ht := hs.inter (convex_ball x r)
  have ht' : s ∩ Metric.ball x r ∈ 𝓝[s] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
  filter_upwards [ht'] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg (y - x)))).mpr fun k => ?_
  exact ht.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd k z hz.1).mono inter_subset_left)
    (fun z hz => (ContinuousMap.norm_coe_le_norm (f' z - f' x) k).trans <|
      by rw [← dist_eq_norm]; exact (hb hz.1 hz.2).le)
    ⟨hx, Metric.mem_ball_self hr⟩ hy

theorem contDiffOn_curry_step {s : Set E} (hs : Convex ℝ s) (n : ℕ)
    {f : E → C(K, F)} {f' : E → C(K, E →L[ℝ] F)}
    (hd : ∀ k y, y ∈ s → HasFDerivWithinAt (fun z => f z k) (f' y k) s y)
    (hc : ContDiffOn ℝ n f' s) :
    ContDiffOn ℝ (n+1) f s := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
  intro x hx
  refine ⟨s, by simpa only [insert_eq_of_mem hx] using self_mem_nhdsWithin,
    by simp,
    (fun y => curryOperator (f' y)), fun y hy => hasFDerivWithinAt_curry hs hy hd (hc.continuousOn y hy),
    ?_⟩
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K, E →L[ℝ] F))
    (F := E →L[ℝ] C(K, F)) curryOperator).comp_contDiffOn hc

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem push {s : Set E} (L : F →L[ℝ] G)
    {f : E → C(K, F)} {n : ℕ∞ω} (h : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun x => ContinuousLinearMap.compLeftContinuous ℝ K L (f x)) s :=
  (ContinuousLinearMap.compLeftContinuous ℝ K L).contDiff.comp_contDiffOn h

theorem contDiffOn_curry_taylor {s : Set E} (hs : Convex ℝ s) {n : ℕ∞}
    {f : E → C(K, F)} (p : E → K → FormalMultilinearSeries ℝ E F)
    (hp : ∀ k, HasFTaylorSeriesUpToOn n (fun x => f x k) (fun x => p x k) s)
    (hc : ∀ i : ℕ, i ≤ n →
      ContinuousOn (fun xk : E × K => p xk.1 xk.2 i) (s ×ˢ univ)) :
    ContDiffOn ℝ n f s := by
  let q (i : ℕ) (x : E) := toContinuousMap (fun k => p x k i)
  have qe (i : ℕ) (hi : i ≤ n) x (hx : x ∈ s) k : q i x k = p x k i :=
    toContinuousMap_eval (continuous_same (f := fun x k => p x k i) (hc i hi) hx) k
  have claim (r i : ℕ) (hi : ↑(i+r) ≤ n) : ContDiffOn ℝ r (q i) s := by
    induction r generalizing i with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_toContinuousMap (hc i (by simpa using hi))
    | succ r ih =>
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin i.succ => E) F).toContinuousLinearEquiv
      let L := L.toContinuousLinearMap
      have hit : (i : ℕ∞) < n :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_add_of_pos_right (Nat.succ_pos r)) hi
      have his : (i.succ : ℕ∞) ≤ n :=
        le_trans (by exact_mod_cast show i.succ ≤ i + r.succ by omega) hi
      rw [Nat.cast_succ]
      refine contDiffOn_curry_step hs r ?_
        (push L (ih i.succ (by rw [show i.succ + r = i + r.succ by omega]; exact hi)))
      intro k x hx
      change HasFDerivWithinAt _ (L (q i.succ x k)) _ _
      rw [qe _ his _ hx]
      exact ((hp k).fderivWithin i (by exact_mod_cast hit) x hx).congr
        (fun y hy => qe _ hit.le _ hy k) (qe _ hit.le _ hx k)
  have qzero : ContDiffOn ℝ n (q 0) s := by
    cases n with
    | top => exact contDiffOn_infty.mpr (fun r => claim r 0 le_top)
    | coe n => exact_mod_cast claim n 0 (by simp)
  let L0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F 0
  refine (push L0 qzero).congr (fun x hx => ?_)
  ext k
  change _ = L0 (q 0 x k)
  rw [qe _ (by simp) _ hx]
  exact ((hp k).zero_eq x hx).symm

theorem contDiffOn_toContinuousMap_eval {s : Set E} {t : Set (E × G)} {f : E × G → F} {g : K → G}
    {n : ℕ∞} (hs : Convex ℝ s)
    (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ n f t)
    (hg : Continuous g) (hgt : ∀ x ∈ s, ∀ k, (x, g k) ∈ t) :
    ContDiffOn ℝ n (fun x => toContinuousMap fun k => f (x, g k)) s := by
  let T := hf.ftaylorSeriesWithin ht
  let p := ftaylorSeriesWithin ℝ f t
  let inc := ContinuousLinearMap.inl ℝ E G
  refine contDiffOn_curry_taylor hs
    (fun x k m => (p (x, g k) m).compContinuousLinearMap fun _ => inc) ?_ ?_
  · intro k
    let addK : E →ᴬ[ℝ] E × G :=
      (ContinuousAffineMap.id ℝ E).prod (.const _ _ (g k))
    apply ((T.comp_continuousAffineMap addK).mono ?_).congr
    · intro x hx
      exact toContinuousMap_eval (hf.continuousOn.comp_continuous (continuous_const.prodMk hg) (hgt x hx)) k
    · exact fun x hx => hgt x hx k
  · intro i hi
    have := T.cont i (by exact_mod_cast hi)
    let L : ((E × G) [×i]→L[ℝ] F) →L[ℝ] E [×i]→L[ℝ] F :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ => inc
    exact L.continuous.comp_continuousOn <| this.comp
      ((continuous_fst.prodMk (hg.comp continuous_snd)).continuousOn)
      (fun xk hx => hgt _ hx.1 _)

end Yamabe.Manifolds

end

end

end OAI
