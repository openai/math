module

public import OAI.Yamabe.LowerBound.Corner.FlatCover
public import OAI.Yamabe.LowerBound.CornerProjection
public import OAI.Yamabe.Surgery.ReferenceCoordinatesData
public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
import OAI.Yamabe.Surgery.Drilling.GlueCorner
import OAI.Yamabe.Surgery.ReferenceCoordinates
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.AtlasLocalCharts

/-!
The transition to the old corner coordinates preserves the vertical subspaces.
-/

namespace OAI

noncomputable section
namespace Yamabe.LowerBound.Corner

open Filter Topology
open Surgery Surgery.Drilling TorusCap Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]

/-- TorusSurgery data from an exceptional chart, multiplicity index j. -/
public abbrev surgery (e : ExceptionalChart X) (j : ℕ) :=
  cornerSurgery j e.width (capped 1 e.raw)

public theorem surgery_admissible (e : ExceptionalChart X) (j : ℕ) :
    (surgery e j).SurgeryConditions :=
  (e.cornerChart.capped one_pos e.pos (by simp)).cornerSurgery_good j

/-- New cover chart to old manifold. -/
@[expose] public def overlap (e : ExceptionalChart X) (j : ℕ) : Cover → X :=
  (surgery e j).tube ∘ (surgery e j).twist ∘ cover j

theorem localDiffeomorphismAt_overlap (e : ExceptionalChart X) (j : ℕ) {x : Cover} (hx : x.1 ≠ 0)
    (hw : ‖x.1‖ < e.width) : LocalDiffeomorphismAt ⊤ (overlap e j) x := by
  have hm : cover j x ∈ (surgery e j).zone := (norm_cover j x).trans_lt hw
  have hn : cover j x ∉ (surgery e j).axis :=
    norm_ne_zero_iff.mp (by rw [norm_cover]; exact norm_ne_zero_iff.mpr hx)
  exact ((surgery_admissible e j).tube_localDiffeomorphismAt _ ((surgery_admissible e j).twist_bij.mapsTo hm)).comp_of_eq
    (((surgery_admissible e j).twist_localDiffeomorphismAt _ ⟨hm, hn⟩).comp (localDiffeomorphismAt_cover j x)) rfl

/-! ### Transition formula

Write P = 8j + 3 and A = a/P. At x = (z,a,b) with z nonzero,
let θ be an argument of z in turns. Pass to the adapted double
cover on the old side. There the angular coordinates can be taken
to be

* α = A + (P−2)θ/2
* β = b + j (θ − A),

since cover rotates z to ζ of argument θ − A, then twist adds
multiples of this argument; finally α lies over the resulting first
angle by 2α = a + (P−2)(θ − A).

Now convert α and β with the halfBack matrix. The momentum
coordinate goes from ζ to ζ turned through α, i.e. z turned
through (P−2)θ/2. Crucially a has dropped out.
-/

def shift (j : ℕ) (θ : ℝ) := (8 * (j : ℝ) + 1) * θ / 2

def firstAngle (j : ℕ) (θ : ℝ) (x : Cover) := reciprocalSlope j * x.2.1 + shift j θ
def secondAngle (j : ℕ) (θ : ℝ) (x : Cover) := x.2.2 + j * (θ - reciprocalSlope j * x.2.1)

def transitionLift (j : ℕ) (θ : ℝ) (x : Cover) : CornerCoordinates :=
  let z := circleRotation (shift j θ) * x.1
  ((z.re, 8 * firstAngle j θ x - 21 * secondAngle j θ x),
   (z.im, -(3 * firstAngle j θ x) + 8 * secondAngle j θ x))

theorem arg_cover (j : ℕ) {x : Cover} (hx : x.1 ≠ 0)
    {θ : ℝ} (hθ : DiskBundle.arg x.1 = (θ : UnitAddCircle)) :
    DiskBundle.arg (cover j x).1 = ((θ - reciprocalSlope j * x.2.1 : ℝ) : UnitAddCircle) := by
  rw [← DiskBundle.arg_mul_toCircle (((θ - reciprocalSlope j * x.2.1 : ℝ) : UnitAddCircle))
    (norm_pos_iff.mpr hx)]
  change DiskBundle.arg (circleRotation _ * _) = DiskBundle.arg (‖x.1‖ * circleRotation _)
  rw [sub_eq_add_neg, circleRotation_add, ← mul_assoc, circleRotation, circleRotation, ← hθ, DiskBundle.norm_mul_toCircle_arg,
    mul_comm]

def twistedCoordinates (j : ℕ) (θ : ℝ) (x : Cover) : AmbientCapPoint :=
  ((cover j x).1, firstAngle j θ x, secondAngle j θ x)

theorem twist_cover (j : ℕ) {x : Cover} (hx : x.1 ≠ 0)
    {θ : ℝ} (hθ : DiskBundle.arg x.1 = (θ : UnitAddCircle)) :
    cornerTwist j (cover j x) = doubleAngle (twistedCoordinates j θ x) := by
  rw [cornerTwist, arg_cover j hx hθ]
  simp only [cover, doubleAngle, twistedCoordinates, Prod.mk.injEq, true_and, ← AddCircle.coe_nsmul,
    ← AddCircle.coe_add]
  constructor
  · congr 1
    unfold firstAngle reciprocalSlope shift
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp; ring
  · simp [secondAngle]

theorem projection_transitionLift (j : ℕ) (θ : ℝ) (x : Cover) :
    rectangularCoordinates (halfBack 1 (twistedCoordinates j θ x)) = cornerProjection (transitionLift j θ x) := by
  simp only [twistedCoordinates, halfBack, cover, Complex.ofReal_one, one_mul]
  rw [← circleRotation, ← mul_assoc, ← circleRotation_add, firstAngle, add_right_comm _ (shift j θ), add_neg_cancel, zero_add]
  simp only [rectangularCoordinates, cornerProjection, transitionLift, firstAngle, Prod.mk.injEq, true_and, ← AddCircle.coe_nsmul,
    ← AddCircle.coe_neg, ← AddCircle.coe_add, ← AddCircle.coe_sub]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, and_self]

theorem overlap_eq (e : ExceptionalChart X) (j : ℕ) {x : Cover} (hx : x.1 ≠ 0)
    (hw : ‖x.1‖ < e.width) {θ : ℝ} (hθ : DiskBundle.arg x.1 = (θ : UnitAddCircle)) :
    overlap e j x = e (cornerProjection (transitionLift j θ x)) := by
  change capped 1 e.raw (cornerTwist j (cover j x)) = _
  rw [twist_cover j hx hθ, e.cornerChart.capped_doubleAngle, ← projection_transitionLift]
  · rfl
  · simpa [norm_halfBack, twistedCoordinates, norm_cover] using hw

theorem transitionLift_add (j : ℕ) (θ : ℝ) (w : Cover) {v : Cover} (hv : v.1 = 0) :
    transitionLift j θ (w + v) = transitionLift j θ w + transitionLift j 0 v := by
  ext <;> simp [transitionLift, firstAngle, secondAngle, shift, hv] <;> ring

theorem cornerProjection_transitionLift_mem (j : ℕ) (θ : ℝ) {x : Cover} {r : ℝ} (hw : ‖x.1‖ < r) :
    cornerProjection (transitionLift j θ x) ∈ CornerCoord.box r := by
  have h : ‖circleRotation (shift j θ) * x.1‖ < r := by simpa [norm_circleRotation]
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

theorem continuousAt_transitionLift (j : ℕ) {x : Cover} {θ : ℂ → ℝ} (hθ : ContinuousAt θ x.1) :
    ContinuousAt (fun w : Cover => transitionLift j (θ w.1) w) x := by
  unfold transitionLift firstAngle secondAngle shift
  have := smooth_circleRotation.continuous
  fun_prop

/-- Transition germ from unrolled post-surgery cover to unrolled
pre-surgery rectangular coordinates. -/
public theorem transition (e : ExceptionalChart X) (j : ℕ) {r : ℝ} (hr : r ≤ e.width)
    {x : Cover} (hx : x.1 ≠ 0) (hw : ‖x.1‖ < r) :
    ∃ g : Cover → CornerCoordinates,
      cornerProjection (g x) ∈ CornerCoord.box r ∧
      overlap e j =ᶠ[𝓝 x] (e ∘ cornerProjection) ∘ g ∧
      LocalDiffeomorphismAt ⊤ g x ∧
      ∃ d : Cover → CornerCoordinates, ∀ w v : Cover, v.1 = 0 →
        g (w + v) = g w + d v ∧ (d v).1.1 = 0 ∧ (d v).2.1 = 0 := by
  obtain ⟨θ, hc, hθ⟩ := (tube_identities.sa_arg (n := ⊤) hx).lift_circle
  let g (w : Cover) := transitionLift j (θ w.1) w
  have he : overlap e j =ᶠ[𝓝 x] (e ∘ cornerProjection) ∘ g := by
    filter_upwards [continuousAt_fst.eventually_ne hx,
      continuousAt_fst.norm.eventually_lt_const (hw.trans_le hr)] with w h1 h2
    exact overlap_eq e j h1 h2 (congrFun hθ w.1)
  refine ⟨g, cornerProjection_transitionLift_mem j _ hw, he, ?_, transitionLift j 0, ?_⟩
  · exact ((localDiffeomorphismAt_overlap e j hx (hw.trans_le hr)).congr he.symm).of_comp_left
      ((e.la (cornerProjection_transitionLift_mem j _ (hw.trans_le hr))).comp (localDiffeomorphismAt_cornerProjection _))
      (continuousAt_transitionLift j hc.continuousAt)
  · intro w v hv
    constructor
    · simp only [g, Prod.fst_add, hv, add_zero]
      exact transitionLift_add j _ w hv
    · simp [transitionLift, hv]

end Yamabe.LowerBound.Corner

end

end OAI
