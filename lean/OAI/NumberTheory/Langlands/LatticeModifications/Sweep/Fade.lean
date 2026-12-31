module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar

/-!
# Real-axis limit of missed ranks on a probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Filter Topology

def fade (x : ℝ) (n : ℕ) : ℍ :=
  ⟨⟨-x, 1 / (n+1 : ℝ)⟩, show 0 < 1 / (n+1 : ℝ) by positivity⟩

lemma fade_height (x : ℝ) (n : ℕ) : (fade x n).im ≤ 1 :=
  div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Local seam for the RF principle, used for regular attaching steps. -/
class FadeAPI [PricingAPI] : Prop where
  limitMiss {C : DGCat.{0}} [Stable C] (R : Drum C)
    {d : ℕ} {A B : (axle d C).Obj}
    (f : A ⟶ B) (x : ℚ) (p : ℝ) :
    Tendsto (fun n => miss (R.sound d (fade x n)) p f) atTop
      (𝓝 (miss R.P p ((tap d C x).map f)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
