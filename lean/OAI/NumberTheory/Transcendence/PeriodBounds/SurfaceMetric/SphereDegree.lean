module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Degrees and the Riemann sphere
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

/-- Use for a nonconstant map of compact connected surfaces, or
a finite covering of a connected base. -/
def fiberDegree {S T : Type} (p : T → S) : ℕ := ⨆ x : S, (p ⁻¹' {x}).ncard

namespace Sail

def inv (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ↑(0 : ℂ) fun z => if z = 0 then .infty else ↑(z⁻¹)

theorem inv_coe_of_ne {z : ℂ} (hz : z ≠ 0) : inv z = ↑(z⁻¹) := by simp [inv,hz]

theorem invol : Function.Involutive inv := by
  intro x; cases x with
  | infty => simp [inv]
  | coe z =>
    by_cases h : z = 0
    · simp [h,inv]
    · rw [inv_coe_of_ne h, inv_coe_of_ne (inv_ne_zero h), inv_inv]

theorem inv_cont : Continuous inv := by
  apply continuous_iff_continuousAt.mpr
  intro x; cases x with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    have h : Tendsto Inv.inv (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    refine ((OnePoint.continuous_coe.tendsto _).comp h).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (inv_coe_of_ne hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst z
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, Function.comp_apply,
        show inv ↑(0 : ℂ) = .infty by simp [inv]]
      have h := @OnePoint.tendsto_coe_infty ℂ _
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
      exact (h.comp tendsto_inv₀_nhdsNE_zero).congr'
        (eventually_mem_nhdsWithin |>.mono fun z h => (inv_coe_of_ne h).symm)
    exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr
      ((eventually_ne_nhds hz).mono fun z h => (inv_coe_of_ne h).symm)

def invert : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := inv
  invFun := inv
  left_inv := invol
  right_inv := invol
  continuous_toFun := inv_cont
  continuous_invFun := inv_cont

@[simp] theorem invert_symm : invert.symm = invert := rfl
@[simp] theorem invert_infty : invert .infty = ↑(0 : ℂ) := rfl
@[simp] theorem invert_zero : invert ↑(0 : ℂ) = .infty := invol .infty
theorem invert_coe {z : ℂ} (hz : z ≠ 0) : invert z = ↑(z⁻¹) := inv_coe_of_ne hz
@[simp] theorem invert_invert (x) : invert (invert x) = x := invol _

def l : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _

def r : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
  l.transHomeomorph invert

@[simp] theorem l_source : l.source = univ := rfl
@[simp] theorem r_source : r.source = univ := rfl
@[simp] theorem l_apply (z) : l z = OnePoint.some z := rfl
@[simp] theorem r_apply (z) : r z = invert z := rfl

theorem l_target : l.target = {OnePoint.infty}ᶜ := by rw [OnePoint.compl_infty]; simp [l]
theorem mem_r_target (x) : x ∈ r.target ↔ invert x ∈ l.target := Iff.rfl

theorem coord_inv {z : ℂ} (h : invert z ∈ l.target) :
    ContDiffAt ℂ ω (l.symm ∘ invert ∘ l) z := by
  have hz : z ≠ 0 := fun hz => (by simp [l_target,hz] at h)
  apply (contDiffAt_id.inv hz).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  change l.symm (invert w) = w⁻¹
  rw [invert_coe hw]
  exact l.left_inv (by simp)

instance : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {l.symm, r.symm}
  chartAt x := x.elim r.symm (fun _ => l.symm)
  mem_chart_source x := by
    cases x with
    | infty =>
      change OnePoint.infty ∈ r.target
      simp [mem_r_target,l_target]
    | coe z =>
      change OnePoint.some z ∈ l.target
      simp [l_target]
  chart_mem_atlas x := by cases x <;> simp

instance : IsSurface (OnePoint ℂ) where
  second := by exact ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  toIsManifold := by
    apply isManifold_of_contDiffOn
    intro e d he hd z hz
    have h (c : OpenPartialHomeomorph ℂ (OnePoint ℂ)) (h : z ∈ c.source) :
        ContDiffAt ℂ ω (c.symm ∘ c) z :=
      contDiffAt_id.congr_of_eventuallyEq (c.eventually_left_inverse h)
    apply ContDiffAt.contDiffWithinAt
    rcases show e = l.symm ∨ e = r.symm from he with rfl|rfl <;>
      rcases show d = l.symm ∨ d = r.symm from hd with rfl|rfl
    · exact h l (by simp)
    · exact coord_inv hz.1.2
    · exact coord_inv hz.1.2
    · exact h r (by simp)

instance : MeasurableSpace (OnePoint ℂ) := borel _
instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

def land : Tile (OnePoint ℂ) where
  toOpenPartialHomeomorph := l
  maximal := IsManifold.subset_maximalAtlas (Or.inl rfl)

def sea : Tile (OnePoint ℂ) where
  toOpenPartialHomeomorph := r
  maximal := IsManifold.subset_maximalAtlas (Or.inr rfl)

@[simp] theorem land_source : land.source = univ := rfl
@[simp] theorem sea_source : sea.source = univ := rfl
@[simp] theorem land_target : land.target = {OnePoint.infty}ᶜ := l_target
@[simp] theorem sea_target : sea.target = {OnePoint.some 0}ᶜ := by
  ext x; change x ∈ r.target ↔ x ≠ OnePoint.some 0
  rw [mem_r_target,l_target]
  exact not_congr (by rw [mem_singleton_iff, ← invert_zero, invert.injective.eq_iff])

@[simp] theorem land_apply (z : ℂ) : land z = OnePoint.some z := rfl
@[simp] theorem sea_apply (z : ℂ) : sea z = invert z := rfl
@[simp] theorem sea_zero : sea 0 = .infty := invert_zero

theorem hol_coe : Hol ((↑) : ℂ → OnePoint ℂ) :=
  fun _ => land.hol (by simp)

theorem hol_invert : Hol invert := by
  intro x; change HolAt invert x; cases x with
  | infty =>
    rw [← sea_zero, sea.holAt_source (by simp)]
    have he : invert ∘ sea = land := funext fun _ => invert_invert _
    rw [he]; exact land.hol (by simp)
  | coe z =>
    rw [← land_apply, land.holAt_source (by simp)]
    exact sea.hol (by simp)

def cap (U : TopologicalSpace.Opens ℂ) (h : (U : Set ℂ)ᶜ.Finite) : Cap U where
  X := OnePoint ℂ
  ι := OnePoint.some ∘ Subtype.val
  hol := hol_coe.comp contMDiff_subtype_val
  embed := OnePoint.isOpenEmbedding_coe.comp U.isOpen.isOpenEmbedding_subtypeVal
  finite := by
    rw [range_comp, Subtype.range_val, OnePoint.compl_image_coe]
    exact (h.image _).union (finite_singleton _)

end Sail

section

variable (U : TopologicalSpace.Opens ℂ) [Nonempty U]

def openTile : Tile U :=
  let e := U.openPartialHomeomorphSubtypeCoe inferInstance
  Tile.ofHol e.symm fun z h => by
    simpa only [e.right_inv h] using holAt_symm (e.map_target h) (contMDiff_subtype_val _)

@[simp] theorem openTile_source : (openTile U).source = ↑U := by
  change (U.openPartialHomeomorphSubtypeCoe inferInstance).target = _
  simp
@[simp] theorem openTile_target : (openTile U).target = univ := rfl
@[simp] theorem openTile_symm : ⇑(openTile U).symm = Subtype.val := rfl
theorem openTile_apply {z : ℂ} (h : z ∈ U) : openTile U z = ⟨z,h⟩ :=
  (openTile U).right_inv (show (⟨z,h⟩ : U) ∈ (openTile U).target by simp)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
