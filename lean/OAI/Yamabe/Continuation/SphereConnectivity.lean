module

public import OAI.Yamabe.Continuation.ConstrainedMaps
public import OAI.Yamabe.Continuation.PolynomialClasses
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace OAI

/-!
# Low-dimensional connectedness of spheres, applied to loop groups

We homotope cubes with constant boundary to the boundary value by perturbing
straight-line homotopies away from zero (if dimension permits).
-/

namespace Yamabe.Continuation.RationalCohomology

open Set unitInterval Module

private theorem perturb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} (hf : Continuous f) (h : finrank ℝ E < finrank ℝ F) :
    ∃ r : C(E, Metric.sphere (0 : F) 1), ∀ x (y : Metric.sphere (0 : F) 1), f x = y → r x = y := by
  obtain ⟨g, hg, ha, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => 1 / 4)
    continuous_const (fun _ => by norm_num)
  change ContDiff ℝ 1 g at hg
  have hgc := hg.continuous
  obtain ⟨v, hv, hv'⟩ := ((hg.differentiable_one).dense_compl_range_of_finrank_lt_finrank h).exists_dist_lt 0
    (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [dist_zero_left] at hv'
  let b x := g x - v - f x
  have hb (x : E) : ‖b x‖ < 1 / 2 := by
    dsimp [b]
    rw [sub_right_comm]
    refine (norm_sub_le ..).trans_lt ?_
    rw [← dist_eq_norm]
    linarith [ha x]
  let u x := min 1 (2 - 2 * ‖f x‖) ⊔ 0
  -- At small norm use g-v to avoid zero. Else small error suffices.
  let z x := f x + u x • b x
  have hzc : Continuous z := by unfold z u b; fun_prop
  have hz (x : E) : z x ≠ 0 := by
    rcases le_total ‖f x‖ (1 / 2) with hsmall|hbig
    · have hu : u x = 1 := by dsimp [u]; rw [min_eq_left (by linarith)]; simp
      unfold z b
      rw [hu, one_smul, add_sub_cancel]
      exact sub_ne_zero.mpr (fun he => hv ⟨x, he⟩)
    · intro h0
      have hfx : f x = -(u x • b x) := eq_neg_of_add_eq_zero_left h0
      rw [hfx, norm_neg, norm_smul, Real.norm_of_nonneg (le_sup_right : 0 ≤ u x)] at hbig
      have hle : u x ≤ 1 := sup_le (min_le_left _ _) zero_le_one
      exact (hb x).not_ge (hbig.trans (mul_le_of_le_one_left (norm_nonneg _) hle))
  refine ⟨⟨(fun x => ⟨NormedSpace.normalize (z x), ?_⟩), ?_⟩, ?_⟩
  · simpa [Metric.mem_sphere] using hz x
  · exact ((hzc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hz x))).smul hzc).subtype_mk _
  · intro x y he
    have hy : ‖y.val‖ = 1 := by simp
    have hu : u x = 0 := by simp [u, he, hy]
    exact Subtype.ext (by
      change NormedSpace.normalize (z x) = _
      simp [z, he, hu, NormedSpace.normalize_eq_self_of_norm_eq_one hy])

private theorem shrink {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G]
    {n : ℕ} (e : G ≃ₜ sphereEucl n) {f : E → G}
    (hf : Continuous f) (p : G) (hd : finrank ℝ E < n) :
    ∃ H : C(I × E, G), (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = p) ∧
      (∀ t x, f x = p → H (t, x) = p) := by
  let z (q : ℝ × E) := (e (f q.2)).val + q.1 • ((e p).val - (e (f q.2)).val)
  obtain ⟨r, hr⟩ := perturb (f := z) (by unfold z; fun_prop) (by simp; omega)
  refine ⟨⟨(fun q => e.symm (r (q.1, q.2))), by fun_prop⟩, fun x => ?_, fun x => ?_, fun t x he => ?_⟩
  all_goals exact e.symm_apply_eq.mpr (hr _ _ (by simp [z, *]))

private theorem shrinkOn {E G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [TopologicalSpace X]
    (i : C(X, E)) (r : C(E, X)) (h : ∀ x, r (i x) = x)
    {n : ℕ} (e : G ≃ₜ sphereEucl n) {f : X → G}
    (hf : Continuous f) (p : G) (hd : finrank ℝ E < n) :
    ∃ H : C(I × X, G), (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = p) ∧
      (∀ t x, f x = p → H (t, x) = p) := by
  obtain ⟨H, h0, h1, he⟩ := shrink e (hf.comp r.continuous) p hd
  exact ⟨⟨(fun q => H (q.1, i q.2)), by fun_prop⟩,
    fun x => (h0 _).trans (congrArg f (h x)), fun _ => h1 _,
    fun _ x h' => he _ _ ((congrArg f (h x)).trans h')⟩

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

private noncomputable def i : C(I, ℝ) := ⟨_, continuous_subtype_val⟩

private noncomputable def r : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, by fun_prop⟩

private theorem ri (x : I) : r (i x) = x := by simp [r, i]

private theorem pathConn {X : Type*} [TopologicalSpace X] (p : X) (h : ∀ x, Joined x p) :
    PathConnectedSpace X :=
  ⟨⟨p⟩, fun x y => (h x).trans (h y).symm⟩

public theorem loop_pathconn (hG : Nonempty (G ≃ₜ sphereEucl 3)) :
    PathConnectedSpace (Loop G) := by
  refine pathConn 1 fun f => ?_
  obtain ⟨H, h0, h1, he⟩ := shrinkOn i r ri hG.some f.continuous 1 (by simp)
  let p (t : I) : Loop G :=
    ⟨⟨fun x => H (t, x), by fun_prop⟩, fun x hx => he _ _ (f.pin x hx)⟩
  exact ⟨⟨⟨p, RelativeMap.continuous_of_uncurry H.continuous⟩, RelativeMap.ext h0, RelativeMap.ext h1⟩⟩

public theorem loop2_pathconn (hG : Nonempty (G ≃ₜ sphereEucl 3)) :
    PathConnectedSpace (Loop (Loop G)) := by
  refine pathConn 1 fun f => ?_
  obtain ⟨H, h0, h1, he⟩ := shrinkOn (i.prodMap i) (r.prodMap r)
    (fun x => Prod.ext (ri x.1) (ri x.2)) hG.some
    (f := fun q => f q.1 q.2) ((f.continuous.comp continuous_fst).eval continuous_snd)
    1 (by simp)
  let p (t x : I) : Loop G :=
    ⟨⟨fun y => H (t, (x, y)), by fun_prop⟩, fun y hy => he _ _ ((f x).pin y hy)⟩
  let q (t : I) : Loop (Loop G) :=
    ⟨⟨p t, RelativeMap.continuous_of_uncurry (H.continuous.comp (continuous_const.prodMk continuous_id))⟩,
      fun x hx => RelativeMap.ext (fun y => he t (x, y) (by simp [f.pin x hx]))⟩
  exact ⟨⟨⟨q, RelativeMap.continuous_of_uncurry (RelativeMap.continuous_of_uncurry
      (H.continuous.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))⟩,
    RelativeMap.ext (fun x => RelativeMap.ext (fun y => h0 (x, y))),
    RelativeMap.ext (fun x => RelativeMap.ext (fun y => h1 (x, y)))⟩⟩

end Yamabe.Continuation.RationalCohomology

end OAI
