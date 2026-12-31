module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-!
# Testing spot used when watching the Y-step at t
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

structure Watch where
  r : ℝ
  pos : 0 < r
  le : r ≤ 1

def Watch.Fits (w : Watch) (m : Meter) : Prop :=
  ∀ {a b : ℝ}, a ≤ w.r → |b| ≤ 7*w.r →
    m.Small I a b (1/256)

lemma Meter.watch {m : Meter} (ok : m.OK) :
    ∃ w : Watch, w.Fits m := by
  obtain ⟨r,hr,h⟩ := m.small_box ok (δ := 1/256) (by norm_num) (by norm_num)
    (show (0:ℝ)<1 by norm_num)
  refine ⟨⟨min (r/7) 1, by positivity, min_le_right ..⟩, ?_⟩
  intro a b ha hb
  change a ≤ min (r/7) 1 at ha
  change |b| ≤ 7 * min (r/7) 1 at hb
  have := min_le_left (r/7) 1
  exact h (by linarith) (by linarith) le_rfl

def Watch.spot (w : Watch) (d : ℕ) (t : ℝ) : ℍ :=
  ⟨⟨-(t+4*w.r), w.r / reach d (1/512)⟩,
    div_pos w.pos (reach_pos _ (by norm_num))⟩

lemma Watch.reach_spot (w : Watch) (d : ℕ) (t : ℝ) :
    reach d (1/512) * (w.spot d t).im = w.r :=
  mul_div_cancel₀ _ (reach_pos _ (by norm_num)).ne'


lemma Watch.left (w : Watch) (d : ℕ) (t : ℝ) :
    d * (1 - angle (w.spot d t) (t + 2*w.r)) < 1/512 := by
  apply complement_small (by norm_num)
  rw [reach_spot]
  change _ ≤ -(_ + -(t+4*w.r))
  linarith [w.pos]

lemma Watch.right (w : Watch) (d : ℕ) (t : ℝ) :
    d * angle (w.spot d t) (t + 6*w.r) < 1/512 := by
  apply angle_small (by norm_num)
  rw [reach_spot]
  change _ ≤ _ + -(t+4*w.r)
  linarith [w.pos]

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
