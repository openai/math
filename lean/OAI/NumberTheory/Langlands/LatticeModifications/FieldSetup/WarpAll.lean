module

public import OAI.NumberTheory.Langlands.LatticeModifications.Warp.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LensView
import OAI.NumberTheory.Langlands.TilingProof
import OAI.NumberTheory.Langlands.CubeChart.DensityTransfer

/-!
# Coordinate freedom on the offset group

Scanner coordinates (lines 12–18): arbitrary independent matrix entries
for our representation. Separately: displacement cubes about identity in
arbitrary fixed smooth chart coordinates. This file concerns the range of
individual choices, not where they are used.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Warp Matrix Filter _root_.Topology Function
open scoped Matrix.Norms.Operator ContDiff

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

attribute [local instance] Plaque.tiling

public lemma warp_ok : S.OkLie := S.recipe_lie

public lemma scanner_regular :
    S.Sees S.chassis.src S.chassis.dst ∧
    S.chart.atPt 0 = 1 ∧
    ContDiffAt ℝ ω (S.rawLie ∘ S.chart.atPt) 0 ∧
    Injective (fderiv ℝ (S.rawLie ∘ S.chart.atPt) 0) :=
  ⟨S.warp_ok.sees, S.warp_ok.chart_param⟩

/-- Requested entries are honored iff independent on the tangent surface. -/
public lemma sees_iff {src dst} (h : S.eyes = some ⟨src, dst⟩) :
    S.Sees src dst ↔ S.chassis.src = src ∧ S.chassis.dst = dst := by
  constructor
  · intro k
    obtain ⟨a, ok, rfl, rfl⟩ := of_sees k
    have e := Option.some.inj ((S.lie_requested ⟨a, ok, h⟩).symm.trans h)
    exact ⟨congrArg OculusRows.src e, congrArg OculusRows.dst e⟩
  · rintro ⟨rfl, rfl⟩
    exact S.scanner_regular.1

public lemma sees_setEyes (src dst) :
    ({ S with eyes := some ⟨src, dst⟩ }).Sees src dst ↔ S.Sees src dst :=
  Iff.rfl

/-- We can make any smooth determinant-normalized lens take effect in `chartAt`.
The request is accepted: the forward and back changes both have quadratic-error
tangent approximations, so the density constant transfers. -/
private lemma deploy (p : Lens S.g) :
    ∃ k, S.chartAt k = p.chart S.chart := by
  let k : CubeStyle := some (Function.update (fun _ => (id, id)) S.g (p.forward.f, p.back.f))
  have e : S.styled k = p.chart S.chart := by
    unfold k
    rw [styled, Function.update_self]
    rfl
  refine ⟨k, Eq.trans (S.chartAt_styled k ?_) e⟩
  rw [viewable, e]
  have h := S.warp_ok.chart_ok
  have j := p.chart_local h.toLocal
  have a : (p.chart S.chart).Coupled S.chart := by
    obtain ⟨K, hK, est⟩ := p.forward.estimate
    exact ⟨j, h.toLocal, p.forward.L.toLinearEquiv, p.forward.det, K, hK,
      h.toLocal.tendsto_coord.eventually est⟩
  have b : S.chart.Coupled (p.chart S.chart) := by
    obtain ⟨K, hK, est⟩ := p.back.estimate
    refine ⟨h.toLocal, j, p.back.L.toLinearEquiv, p.back.det, K, hK, ?_⟩
    filter_upwards [h.toLocal.tendsto_coord.eventually p.undo, j.tendsto_coord.eventually est]
      with x hx k using (show p.back.f ((p.chart S.chart).coord x) = _ from hx) ▸ k
  exact ⟨CubeChart.transferDensity j h a.shape b.shape rfl, a⟩

variable (q : (Fin S.g → ℝ) → Offset S.n F) (h0 : q 0 = 1)
  (hc : ContDiffAt ℝ 2 (S.rawLie ∘ q) 0)
  (hi : Injective (fderiv ℝ (S.rawLie ∘ q) 0))

include h0 hc hi

/-- Every C² parameterization about identity (with injective derivative)
gives a displacement style, exactly realizing that parameterization
up to a constant choice of units. -/
public lemma styled_full :
    ∃ k : CubeStyle, ∃ c : ℝ, 0 < c ∧
      c ^ S.g = |LinearMap.det (fderiv ℝ (S.chart.coord ∘ q) 0).toLinearMap| ∧
      (∀ᶠ x in 𝓝 0, (S.chartAt k).atPt (c • x) = q x) ∧
      (∀ᶠ ℓ in 𝓝 0, (S.chartAt k).cube (c * ℓ) = q '' {x | ‖x‖ ≤ ℓ / 2}) ∧
      Tendsto (fun ℓ =>
        (Offset.Haar S.n F S.b).real (q '' {x | ‖x‖ ≤ ℓ / 2}) / ℓ ^ S.g)
        (𝓝[>] 0) (𝓝 (S.chart.c * c ^ S.g)) := by
  have h := S.warp_ok
  obtain ⟨t, s, i⟩ := h.read_param q h0 hc hi
  obtain ⟨p, c, pos, d, j⟩ := focus S.g_pos (by simp [h0, h.chart_ok.coord_one]) s i
  obtain ⟨k, e⟩ := S.deploy p
  have r : ∀ᶠ x in 𝓝 0, (S.chartAt k).atPt (c • x) = q x := by
    rw [e]
    filter_upwards [t.eventually h.chart_ok.near] with x hx
    exact (congrArg S.chart.atPt (j x)).trans hx
  have density := scaled_density (h.chartAt_ok k) pos r
  exact ⟨k, c, pos, d, r, scaled_cube pos r, density⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
