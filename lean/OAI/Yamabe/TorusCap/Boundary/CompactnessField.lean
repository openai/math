module

public import OAI.Yamabe.TorusCap.Boundary.CompactnessSmoothingData
public import OAI.Yamabe.Sobolev.HartleyDefs
public import OAI.Yamabe.Sobolev.ModesDefs
import OAI.Yamabe.TorusCap.Boundary.CompactnessFormula
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.TorusCap.Boundary.CompactnessSmooth

namespace OAI

/-! # The tangential field on a collar

Normalize time on each half to distance from boundary. Derive
the evolution for the tangential component of a solution in
temporal gauge; also recover the desired smoothness from rapid
decay of this field.
-/

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Compactness

open Manifolds Monopole Collar TemporalGauge Sobolev
open Set Filter
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

/-- The half-collar length. -/
abbrev len : ℝ := 1/8

/-- Normalized time interval. -/
abbrev span := Ico 0 len

/-- False on the left half, true on the right. -/
@[expose] def side (b : Bool) : Side := if b then .pos else .neg

@[expose] def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

variable {b : Bool} {t : ℝ}

private theorem toSubdivision : sign b * t ∈ (side b).span len ↔ t ∈ span := by
  cases b <;> simp [sign, side, Side.span, span, and_comm]

private theorem sign_cancel (b : Bool) (t : ℝ) : sign b * (sign b * t) = t := by
  cases b <;> simp [sign]

theorem half_mem (b : Bool) (ht : t ∈ span) (y : Tor3) :
    (sign b * t, y) ∈ halfOpen (side b) :=
  mem_halfOpen.mpr (toSubdivision.mpr ht)

private def orient (b : Bool) (x : Cyl) : Cyl := (sign b * x.1, x.2)

private theorem smooth_orient (b : Bool) {n : ℕ∞} : Smooth n (orient b) :=
  (smooth_fst.const_smul (sign b)).prodMk smooth_snd

/-- Normalized tangential field. -/
@[expose] def field (b : Bool) (z : Configuration Cyl) (t : ℝ) (y : Tor3) : TangentialFiber :=
  (pack (z (sign b * t, y))).tan

/-- Nonlinearity of the evolution equation. -/
def quad : TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber :=
  formula.choose.bilinearComp BoundaryFiber.ofTan BoundaryFiber.ofTan

variable {z : Configuration Cyl} {θ : TorusAngles} {C : ℝ}

namespace TemporalBounds

variable (h : TemporalBounds C (side b) θ z)
include h

theorem smoothOn_field : SmoothOn 4 (Function.uncurry (field b z)) (span ×ˢ univ) :=
  (((h.reg.comp (s := span ×ˢ univ) (smooth_orient b).smoothOn
    (fun _ hx => half_mem b hx.1 _)).clm pack.toContinuousLinearMap).clm BoundaryFiber.tanL).congr
    (fun _ _ => (BoundaryFiber.tanL_apply _).symm)

theorem smooth_field (ht : t ∈ span) : Smooth 4 (field b z t) := fun y =>
  h.smoothOn_field.comp ((smoothOn_const (y := t)).prodMk smoothOn_id) (fun _ hy => ⟨ht, hy⟩) y (mem_univ _)

private theorem pack_eq {x : Cyl} (hx : x ∈ halfOpen (side b)) :
    pack (z x) = BoundaryFiber.ofTan (pack (z x)).tan :=
  BoundaryFiber.ext (by simp [h.normal x hx]) (by simp)

end TemporalBounds

/-- Rewrite the first-order part on temporal fields. -/
private theorem temporal_first {s : Set ℝ} (hs : UniqueDiffOnLeaves s) {u : Cyl → TangentialFiber}
    {t : ℝ} (ht : t ∈ s) {y : Tor3} (hu : SmoothWithin 1 u (s ×ˢ univ) (t,y)) :
    firstW (BoundaryFiber.ofTan ∘ u) (s ×ˢ univ) (t,y) =
      diffWithin (fun x => u (x,y)) s t 1 + boundaryHessian 0 (fun w => u (t,w)) y := by
  have he : (t,y) ∈ s ×ˢ univ := ⟨ht, mem_univ _⟩
  have hL : SmoothAt 1 BoundaryFiber.ofTan (u (t,y)) := smoothAt_id.clm _
  rw [firstW, diffWithin_comp_smoothAt he (hs.prod uniqueDiffOnLeaves_univ) hL hu,
    diff_selfModel, BoundaryFiber.ofTan.fderiv,
    diffWithin_left ht hs (mem_univ _) hu]
  simp only [boundaryHessian, nablaTangentialFiber, sliceDerivative, Manifolds.diff,
    diffWithin_right (mem_univ _) uniqueDiffOnLeaves_univ ht hu]
  simp

private theorem udSpan (b : Bool) : UniqueDiffOnLeaves ((side b).span len) := by
  apply uniqueDiffOnLeaves_of_uniqueDiffOn
  cases b
  · exact uniqueDiffOn_Ioc _ _
  · exact uniqueDiffOn_Ico _ _

/-- Evolution of the normalized tangential field. -/
theorem TemporalBounds.evol (h : TemporalBounds C (side b) θ z)
    (ht : t ∈ span) (y : Tor3) :
    HasDerivWithinAt (fun x => field b z x y)
      (-sign b • (boundaryHessian 0 (field b z t) y +
        quad (field b z t y) (field b z t y)))
      span t := by
  let a := sign b * t
  let s := (side b).span len
  have ha : a ∈ s := toSubdivision.mpr ht
  have he : (a,y) ∈ halfOpen (side b) := half_mem b ht y
  let u (x : Cyl) := (pack (z x)).tan
  have hz := h.reg.of_le (show 1 ≤ (4:ℕ∞) by decide)
  have hu : SmoothOn 1 u (halfOpen (side b)) :=
    ((hz.clm pack.toContinuousLinearMap).clm BoundaryFiber.tanL).congr
      (fun _ _ => (BoundaryFiber.tanL_apply _).symm)
  have eq : EqOn (pack ∘ z) (BoundaryFiber.ofTan ∘ u) (halfOpen (side b)) :=
    fun _ hx => h.pack_eq hx
  have hf : firstW (pack ∘ z) (halfOpen (side b)) (a,y) =
      firstW (BoundaryFiber.ofTan ∘ u) (halfOpen (side b)) (a,y) := by
    rw [firstW, firstW, diffWithin_congr_on he eq]
  have hop := (formula.choose_spec.packOut_opW (ud_halfOpen _) hz he).symm
  rw [hf, h.pack_eq he, h.op he, Pi.zero_apply, map_zero] at hop

  change firstW _ (s ×ˢ univ) _ + _ = _ at hop
  rw [temporal_first (udSpan b) ha (hu _ he), add_assoc, add_eq_zero_iff_eq_neg] at hop
  let v (x : ℝ) := u (x,y)
  change diffWithin v s a 1 = -(boundaryHessian 0 (field b z t) y +
    quad (field b z t y) (field b z t y)) at hop
  have hv : SmoothOn 1 v s := hu.comp (smoothOn_id.prodMk smoothOn_const) (fun _ hx => ⟨hx, mem_univ _⟩)
  have hd : HasDerivWithinAt v (diffWithin v s a 1) s a := by
    rw [diffWithin_selfModel]
    exact ((hv a ha).contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt.hasDerivWithinAt
  have hm : HasDerivWithinAt (fun x => sign b * x) (sign b) span t := by
    simpa using ((hasDerivAt_id' t).const_mul (sign b)).hasDerivWithinAt (s := span)
  rw [neg_smul, ← smul_neg, ← hop]
  exact hd.scomp t hm (fun _ hx => toSubdivision.mpr hx)

private def principal : ((Fin 3 → ℝ) →L[ℝ] TangentialFiber) →L[ℝ] TangentialFiber :=
  ∑ i, TangentialFiber.sym i ∘L ContinuousLinearMap.apply ℝ TangentialFiber (Hexagonal.e i)

private theorem principal_apply (u : Tor3 → TangentialFiber) (y : Tor3) :
    principal (Manifolds.diff u y) = boundaryHessian 0 u y := by
  simp [principal, boundaryHessian, nablaTangentialFiber, sliceDerivative]

private def unpack : TangentialFiber →L[ℝ] ConfigurationFiber Cyl :=
  pack.symm.toContinuousLinearMap ∘L BoundaryFiber.ofTan

private theorem unpack_apply (h : TemporalBounds C (side b) θ z)
    {x : Cyl} (hx : x ∈ halfOpen (side b)) :
    unpack (Function.uncurry (field b z) (orient b x)) = z x := by
  change pack.symm (BoundaryFiber.ofTan (pack (z (sign b * (sign b * x.1), x.2))).tan) = _
  rw [sign_cancel, Prod.mk.eta, ← h.pack_eq hx, pack.symm_apply_apply]

/-- Rapid decay of normalized tangential fields suffices. -/
theorem smooth_of_decay {I : Type*} (l : Ultrafilter I)
    {z : I → Configuration Cyl} {θ : I → TorusAngles}
    (h : ∀ i, TemporalBounds C (side b) (θ i) (z i))
    (hd : ∀ s : ℝ, ∀ a < len, ∃ D : ℝ, ∀ i, ∀ t ∈ Icc 0 a, ∀ k,
      frequencyWeight s k * ‖hartleyCoefficient (field b (z i) t) k‖ ≤ D) :
    TemporalGaugeSmooth l (side b) z := by

  obtain ⟨v, hv⟩ := rapid_smooth l len (sign b) principal quad (fun i => field b (z i))
    (fun i _ ht => ((h i).smooth_field ht).continuous)
    (fun i t ht y => by rw [principal_apply]; exact (h i).evol ht y) hd
  let z₀ : Configuration Cyl := unpack ∘ v ∘ orient b
  have hz : SmoothOn ⊤ (FilterLimit.extend₂ (l := (l : Filter I)) z z₀)
      (univ ×ˢ halfOpen (side b)) := by
    refine ((hv.comp (smoothOn_fst.prodMk ((smooth_orient b).comp smooth_snd).smoothOn) ?_).clm unpack).congr ?_
    · rintro ⟨p, x⟩ hx
      refine ⟨mem_univ _, ?_, mem_univ _⟩
      apply (toSubdivision (b := b)).mp
      change sign b * (sign b * x.1) ∈ _
      rw [sign_cancel]
      exact hx.2.1
    · rintro ⟨p, x⟩ hx
      cases p with
      | limitPoint => rfl
      | «at» i => exact (unpack_apply (h i) hx.2).symm
  refine ⟨Eventually.of_forall fun i => ?_, z₀, fun x hx => hz _ ⟨mem_univ _, hx⟩⟩
  exact hz.comp ((smoothOn_const (y := .at i)).prodMk smoothOn_id) (fun _ hx => ⟨mem_univ _, hx⟩)

end Yamabe.TorusCap.Boundary.Compactness

end

end

end OAI
