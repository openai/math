module

public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import Mathlib.Analysis.InnerProductSpace.Defs
public import OAI.Yamabe.Fredholm.ManifoldOrientation
import OAI.Yamabe.Fredholm.OrientationMaps
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Orientation.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OAI

/-!
# Small positive charts

Auxiliary to classification on homeomorphic spheres.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open OpenPartialHomeomorph in
/-- A small zoom into a prescribed neighborhood. -/
private theorem exists_zoom {c : E} {s : Set E} (hs : s ∈ 𝓝 c) :
    ∃ f g : E → E, f 0 = c ∧ range f ⊆ s ∧ ∀ x, LocalInverseAt ⊤ f g x := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  let e := univBall c r
  have h₀ (x) : x ∈ e.source := by simp [e]
  have h₁ (x) : e x ∈ Metric.ball c r := by
    rw [← univBall_target c hr]; exact e.map_source (h₀ x)
  refine ⟨e, e.symm, univBall_apply_zero c r, range_subset_iff.mpr (fun x ↦ hr' (h₁ x)), fun x ↦ ?_⟩
  exact
    { smoothAt := SmoothAt.of_contDiff contDiff_univBall
      inv_smoothAt := SmoothAt.of_contDiffOn contDiffOn_univBall_symm (Metric.isOpen_ball.mem_nhds (h₁ x))
      left := Eventually.of_forall fun _ ↦ e.left_inv (h₀ _)
      right := (e.open_target.eventually_mem (e.map_source (h₀ x))).mono fun _ ↦ e.right_inv }

open Yamabe.Fredholm

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem exists_correction (p q : LinearOrientation E) :
    ∃ L : E ≃L[ℝ] E, LinearOrientation.Pos p q L := by
  rcases Int.units_eq_one_or (q /ₛ p) with h | h
  · refine ⟨.refl ℝ E, Function.bijective_id, ?_⟩
    change LinearOrientation.fmap LinearMap.id p = q
    simpa using (sdiv_eq_one_iff_eq.mp h).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let K := (ℝ ∙ v)ᗮ
  have hdet : K.reflection.toLinearMap.det = -1 := by
    rw [Submodule.det_reflection]
    have hk : Module.finrank ℝ Kᗮ = 1 :=
      (congrArg (fun s : Submodule ℝ E => Module.finrank ℝ s)
       (Submodule.orthogonal_orthogonal _)).trans (finrank_span_singleton hv)
    rw [hk, pow_one]
  refine ⟨K.reflection.toContinuousLinearEquiv, K.reflection.bijective, ?_⟩
  change LinearOrientation.fmap K.reflection.toLinearMap p = q
  rw [LinearOrientation.fmap_eq_sign_smul K.reflection.bijective, hdet, LinearOrientation.sign_of_neg (by norm_num), ← h, sdiv_smul]

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [Unparameterized X] [RegularModel X ⊤] [Boundaryless X]

/-- A small smooth chart, positive for prescribed orientations. -/
theorem Orientation.Regular.exists_pos_chart {o : Orientation X} (ho : o.Regular)
    (p : LinearOrientation E) (x : X)
    (s : Set X) (hs : s ∈ 𝓝 x) :
    ∃ f : E → X, ∃ g : X → E, f 0 = x ∧ range f ⊆ s ∧
      (∀ y, LocalInverseAt ⊤ f g y) ∧ (const p).PreservesOrientation o f := by
  have hc : LocalInverseAt ⊤ (coord x) (inverseCoord x) x := by
    have hx : leafTarget x ∈ 𝓝 (coord x x) := Boundaryless.inside x
    exact
      { smoothAt := smoothAt_coord_self _
        inv_smoothAt := (smoothOn_inverseCoord x).smoothAt hx
        left := mem_of_superset (chartSource_mem x) (fun _ ↦ inverseCoord_coord_plain)
        right := mem_of_superset hx (fun _ ↦ coord_inverseCoord) }
  have hi := hc.symm
  have hs' : ∀ᶠ a in 𝓝 (coord x x), inverseCoord x a ∈ s :=
    hi.smoothAt.continuousAt (by rw [inverseCoord_coord_self]; exact hs)
  obtain ⟨u, v, h0, hu, hiu⟩ := exists_zoom (hs'.and hi.eventually)
  let f := inverseCoord x ∘ u
  let g := v ∘ coord x
  have hf (y) : LocalInverseAt ⊤ f g y := (hu (mem_range_self y)).2.comp (hiu y)

  -- The pulled orientation is constant.
  have hsmooth : Smooth 1 f := fun y ↦ (hf y).smoothAt.of_le le_top
  have hb (y) : Function.Bijective (diff f y) :=
    ((hf y).of_le le_top).diff_bijective
  let q := (o.pull f) 0
  have hq : (Orientation.const q).PreservesOrientation o f :=
    (Orientation.regular_const q).pos_of_preconnected ho hsmooth hb
      ((o.preservesOrientation_pull hb).apply 0)

  obtain ⟨L, hL⟩ := exists_correction p q
  refine ⟨f ∘ L, L.symm ∘ g, ?_, ?_, fun y ↦ (hf _).comp (.cle _), ?_⟩
  · simp [f, h0, inverseCoord_coord_self]
  · exact range_subset_iff.mpr fun y ↦ (hu (mem_range_self (L y))).1
  · refine hq.comp ?_ hsmooth (fun _ ↦ (LocalInverseAt.cle L).smoothAt)
    intro y _
    change LinearOrientation.Pos p q (diff L y)
    rw [diff_selfModel, L.fderiv]
    exact hL

end Yamabe.Manifolds

end

end OAI
