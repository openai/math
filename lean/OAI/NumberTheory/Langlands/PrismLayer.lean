module

public import OAI.NumberTheory.Langlands.LMS.Solar.Prism
public import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.RecognitionLevel

/-! J from the prism of a solar map. -/

public section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

theorem IsSolar.prism_rect {X Y : Type*}
    [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X] [BTMetric X]
    [BTCone X] [LampOK X] [Scannable X]
    [Lattice Y] [Ranked Y] [BT Y] {p : Y}
    {f : X → Y} (h : IsSolar 0 p f) (w : PosReal) (u : Lamp X) :
    (h.prism.rect w u).val.val = f (dilate w u.val) :=
  h.prism_rect_of_scan w u (by rw [scanLamp_dilate, scanLamp_lamp])

namespace LMS.Solar

variable {C : Ac} [Tensor C] [Rows C] {G L : LMS C} [G.Cone]
  (R : G.Solar L) {A : Row C} [LampOK (G A)] [Scannable (G A)]

theorem prism_rect (w : PosReal) (u : Lamp (G A)) :
    ((R.prism A).rect w u).val.val = R (dilate w u.val) :=
  (R.isSolar A).prism_rect ..

theorem prism_J (x : G A) (z : L A) :
    (R.prism A).J (scanLamp (G A) x) z = R.J x z := by
  unfold Prism.J J
  congr 1
  funext s
  have hx : (scanLamp (G A) x).d2 0 = dist x 0 := by
    change dist (scanLamp (G A) x) 0 = _
    simpa using dist_scanLamp x 0
  have h := (R.prism_sends (dilate s x)).send_eq
  rw [scanLamp_dilate] at h
  rw [hx, ← h, dist_eq_d₂ (Prism.send ..) z]
  rfl

theorem J_lamp_fee {a b : ℝ} {z : L A} (hab : a ≤ b)
    (ha : shift 0 a ≤ z) (hb : z ≤ shift 0 b) (u : Lamp (G A)) :
    R.J u.val z = (R.prism A).fee z a b u := by
  have := BTMetric.rankCC (L A)
  rw [← prism_J, scanLamp_lamp]
  exact (R.prism A).J_ind hab ha hb u

theorem J_lamp (u : Lamp (G A)) {w : ℝ} (hw : 0 < w)
    {z : L A} (h : 0 ≤ z) (k : z ≤ shift 0 w) :
    R.J u.val z = rk (R (dilate w u.val) ⊓ z) := by
  rw [R.J_lamp_fee hw.le (by rwa [shift_zero]) k,
    Prism.fee_evaluate, Prism.strip_zero _ (⟨w, hw⟩ : PosReal) _, prism_rect]
  simp

end OAI.NumberTheory.Langlands.LMS.Solar
