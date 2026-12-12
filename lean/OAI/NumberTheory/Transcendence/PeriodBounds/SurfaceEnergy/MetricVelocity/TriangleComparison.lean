module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Convexity
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Midpoints
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# CN and Euclidean triangle comparison

Credits: Midpoint characterization reuses PeriodRelations / CAT.
For CN and (numeric) triangle comparison see also prior
OAI LinearAlgebra SpectralBooks BookComparison. Here we
use triangles in the complex plane.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Scenes
open OAI.NumberTheory.Transcendence.Schanuel.CAT Metric
open scoped unitInterval

variable {X : Type*} [MetricSpace X] {x y : X} {f : I → X}

private theorem Segment.to_left (h : Segment x y f) (t : I) :
    dist (f t) x = t * dist x y := by
  simpa [h.left, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (unitInterval.nonneg t)]
    using h.dist_eq t 0

private theorem chord_segment [Space X] (x y : X) : Segment x y (chord x y) :=
  ⟨chord_zero x y, chord_one x y, dist_chord_time x y⟩

private theorem Segment.eq [Space X] (h : Segment x y f) : f = chord x y := by
  ext t
  apply eq_chord (h.to_left t).le
  have hd : dist t (1 : I) = 1 - (t : ℝ) := by
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    exact abs_of_nonneg (unitInterval.one_minus_nonneg t)
  simpa only [h.right, hd] using (h.dist_eq t 1).le

private theorem plane (a b : ℂ) : Segment a b (side a b) where
  left := by simp [side]
  right := by simp [side]
  dist_eq s t := by
    simpa only [Subtype.dist_eq, side, AffineMap.lineMap_apply_module] using
      dist_lineMap_lineMap a b (s : ℝ) (t : ℝ)

private theorem law (a b c : ℂ) (t : I) :
    dist a (side b c t) ^ 2 =
      (1 - (t : ℝ)) * dist a b ^ 2 + t * dist a c ^ 2 -
        (1 - (t : ℝ)) * t * dist b c ^ 2 := by
  -- Adapted algebra step from OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.TensorRate Bail Kirsz, hilbert.
  simp only [side, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem triangle (x y z : X) : ∃ a b c, Comparison x y z a b c := by
  let s := sphere (0 : ℂ) (dist z x)
  have hs : IsPreconnected s :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  let f : ℂ → ℝ := dist (dist y x : ℂ)
  have ha : (dist z x : ℂ) ∈ s := by simp [s]
  have hb : ((-dist z x : ℝ) : ℂ) ∈ s := by simpa only [s, mem_sphere_iff_norm,
    sub_zero, Complex.ofReal_neg, norm_neg] using ha
  have hf : ContinuousOn f s := by unfold f; fun_prop
  have he : dist y z ∈ f '' s := by
    apply hs.intermediate_value ha hb hf
    simp only [Set.mem_Icc, f, Complex.isometry_ofReal.dist_eq, Real.dist_eq, sub_neg_eq_add]
    exact ⟨abs_dist_sub_le .., (dist_triangle_right y z x).trans (le_abs_self _)⟩
  obtain ⟨c, hc, hc'⟩ := he
  refine ⟨0, dist y x, c, ?_, ?_, hc'.symm⟩
  · simp [dist_comm]
  · rwa [dist_comm, dist_comm 0 c, eq_comm]

private theorem triangleCAT [Space X] : TriangleCAT X where
  segment x y := ⟨_, chord_segment ..⟩
  compare x y z a b c h f g hf hg s t := by
    obtain ⟨hxy, hxz, hyz⟩ := h
    rw [hf.eq, hg.eq]
    have hx : dist (chord x y s) x = dist (side a b s) a := by
      rw [dist_chord_left, (plane ..).to_left, hxy]
    have hz : dist (chord x y s) z ^ 2 ≤ dist (side a b s) c ^ 2 := by
      rw [dist_comm, dist_comm _ c, law, dist_comm c a, dist_comm c b,
        ← hxz, ← hyz, ← hxy, dist_comm x z, dist_comm y z]
      exact cn ..
    refine le_of_sq_le_sq ((cn ..).trans ?_) dist_nonneg
    rw [law, hx, hxz]
    exact sub_le_sub (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hz (unitInterval.nonneg t))) le_rfl

private theorem TriangleCAT.space (h : TriangleCAT X) : Space X where
  segment x y t := by
    obtain ⟨f, hf⟩ := h.segment x y
    refine ⟨f t, fun z => ?_⟩
    obtain ⟨g, hg⟩ := h.segment x z
    obtain ⟨a, b, c, hab⟩ := triangle x y z
    have hd := h.compare x y z a b c hab f g hf hg t 1
    rw [hg.right, (plane ..).right, dist_comm _ z, dist_comm _ c] at hd
    refine (pow_le_pow_left₀ dist_nonneg hd 2).trans ?_
    rw [law, dist_comm z x, dist_comm z y, hab.1, hab.2.1, hab.2.2, dist_comm c a, dist_comm c b]

private theorem half [Space X] (x y : X) : HalfTest x y (chord x y halfTime) := by
  intro z
  refine (cn ..).trans (le_of_eq ?_)
  rw [coe_halfTime]
  ring

private theorem ofHalf [CompleteSpace X] (h : ∀ x y : X, ∃ m, HalfTest x y m) : Space X := by
  apply of_midpoints
  intro x y
  obtain ⟨m, hm⟩ := h x y
  exact ⟨m, fun z => (hm z).trans (le_of_eq (by ring))⟩

public theorem cn_characterization.{u} : CN.{u} where
  triangle := ⟨fun _ => triangleCAT, TriangleCAT.space⟩
  exists_comparison := triangle
  euclidean a b := ⟨plane a b, fun t => by
    simp only [side, unitInterval.coe_symm_eq, sub_sub_cancel]
    exact add_comm ..⟩
  midpoint h := by
    refine ⟨⟨fun _ x y f hf => ?_, fun h' => ofHalf fun x y => ?_⟩,
      fun _ x y => ⟨_, half x y⟩, ofHalf⟩
    · rw [hf.eq]; exact half x y
    · obtain ⟨f, hf⟩ := h x y
      exact ⟨_, h' x y f hf⟩
  segment a b _ := ⟨Segment.eq, (· ▸ chord_segment a b)⟩
  half := half

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Scenes
