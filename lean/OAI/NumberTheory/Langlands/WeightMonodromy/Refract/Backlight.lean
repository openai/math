module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample.Slot
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureApprox
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorClosure
import OAI.NumberTheory.Langlands.Bose.Closure
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! Calibration of ordinary windows by packets along square-body rays. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open Thread MT Bose Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)} {G : Geo finiteKit}
  (C : Input T G) {n : ℕ} (A : Sample p n)

namespace Backlight

/-- Packet for fee F; body size t. -/
def ray (F : ℂ → ℝ) (t : ℝ) : Panel T (labOf A).lab :=
  T.sensorOne _ (Body.square t) F (fun _ x ↦ A.lift x)

def admissible (F : ℂ → ℝ) : Prop :=
  ∃ a, Band a (Nat.card A.residue * a) F

def view (F : ℂ → ℝ) :=
  C.showPanel (ray A F 0)

/-- Ray properties in raw panel geometry. The `flow` equality primarily
serves to identify distances of the displayed states (`showPanel`, thus
using `C.beam.wk`) with limiting normalized raw distances along the rays,
by `C.beam.metric`. Geodesic and bounded-distance properties stated explicitly. -/
structure Lit (F : ℂ → ℝ) : Prop where
  valid (t : ℝ) (ht : 0 ≤ t) : (ray A F t).Valid C.M
  display (t : ℝ) (ht : 0 ≤ t) : C.showPanel (ray A F t) = warm (view C A F) t
  speed {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist ((ray A F s).pt C.M) ((ray A F t).pt C.M) ^ 2 =
      Real.log (Nat.card A) * area * (s - t)^2
  bounded : ∃ m, ∀ t : ℝ, 0 ≤ t →
    dist ((ray A F t).pt C.M) (C.M.square _ t) ≤ m
  flow {t : ℝ} (ht : 0 ≤ t) :
    LMS.flow (C.M.square _) ((ray A F 0).pt C.M) t = (ray A F t).pt C.M

end Backlight

open Backlight

/-- Calibration of ordinary windows from an optic. -/
structure Backlit (O : Optic (makeBank C) p .base) : Prop where
  lit {F} : admissible A F → Lit C A F
  pl {f} (hf : OFit .base A f) {F} (hF : admissible A F)
    (eq : shadow F =ᵐ[rays] f) : (O.plain A f).state = view C A F
  painted {f} (hf : OFit .base A f) :
    Paint f (paint f) ∧ (∀ j, admissible A (paint f j)) ∧
    Tendsto (fun j ↦ view C A (paint f j)) atTop (𝓝 (O.plain A f).state)

attribute [local instance] pictureAPI sensorAPI freshAPI

private lemma lit_ray (r : T.Rated) {F : ℂ → ℝ} (h : admissible A F) :
    Lit C A F := by
  obtain ⟨a,hF⟩ := h
  have sl := A.slot r
  let L := (labOf A).lab
  have M := C.M.sensorLaw
  have valid (t : ℝ) : (ray A F t).Valid C.M := M.validOne L sl _ hF
  have flow (t : ℝ) (ht : 0 ≤ t) :
      LMS.flow (C.M.square _) ((ray A F 0).pt C.M) t = (ray A F t).pt C.M := by
    have e := PictureAPI.sensor_flow C.M L sl (Body.square 0)
      (f := fun _ ↦ F) (fun _ ↦ ⟨_,hF⟩) ht
    have s : Body.square 0 + Body.square t = Body.square t := by
      apply Body.ext
      ext z
      simp [Body.pts_add]
    rwa [s] at e
  refine ⟨fun t _ ↦ valid t, ?_, ?_, ?_, fun ht ↦ flow _ ht⟩
  · intro t ht
    have e := C.beam.flows L _ (valid 0).centered ht
    exact (congrArg (C.beam.wk L) (flow t ht).symm).trans e
  · intro s t hs ht
    have e := M.metricOne L sl (Body.square s) (Body.square t) hF hF
    rwa [Body.energy_square hs ht, excessEnergy_self, add_zero, ← mul_assoc] at e
  · refine ⟨Real.sqrt (excessEnergy 0 0 F 0), ?_⟩
    intro t _
    have e := M.metricOne L sl (Body.square t) (Body.square t) hF (Band.zero hF.pos _)
    rw [Thermal.sensorOne_zero, PictureAPI.body_poly, Body.energy_self, mul_zero,
      zero_add] at e
    apply le_of_eq
    rw [← Real.sqrt_sq dist_nonneg]
    congr 1
    exact e.trans (by simp [excessEnergy])

variable {C} in
theorem panel_limit (r : T.Rated) (O : Optic (makeBank C) p .base)
    (o : RayLaw C O) (A : Sample p n) : Backlit C A O := by
  let L := (labOf A).lab
  let y : T.Tag → Unit → L → Cp p := fun _ _ x ↦ A.lift x
  have h : T.Fresh (Nat.card A.residue) y := A.slot r
  have tap : IsTap 0 := .const _
  have B : Realized 0 0 (Body.square 0) := fun _ _ ↦ by simp
  refine ⟨lit_ray C A r, ?_, ?_⟩
  · intro f hf F hF eqn
    rw [o.plain_ray A hf]
    have e := C.pictureLaw.realized L h tap B (g := fun _ ↦ f)
      (f := fun _ ↦ F) (fun _ ↦ hF) (fun _ ↦ eqn)
    rwa [warm_zero] at e
  · intro f hf
    have img : Images (Nat.card A.residue) (fun _ : Unit ↦ f) :=
      let ⟨_,i,b⟩ := hf.narrow
      fun _ ↦ ⟨_,i,hf.toFrame,b⟩
    refine ⟨hf.toFrame.paint_ok, fun j ↦ img.paint_band (fun _ ↦ Nat.card_pos) j (), ?_⟩
    rw [o.plain_ray A hf, Metric.tendsto_nhds]
    intro ε pos
    filter_upwards [C.uniform_paint (L := L) tap img pos] with j hj
    rw [dist_comm]
    have e := C.show_paint h tap B img j
    rw [warm_zero] at e
    have b := hj h
    rwa [← e] at b

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
