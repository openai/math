module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Complement
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SmallSpan
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension

/-!
# Uniformity on fresh small resources
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open TensorBound
open TensorBound.Cross (led trail)
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : ℝ}

namespace TensorBound

def breeze (m : PortLayout) (h : ℝ) := (far m h - h) * Real.log (Fintype.card m.port)

lemma tends_breeze (m : PortLayout) : Tendsto (breeze m) atTop (𝓝 0) := by
  unfold breeze
  simpa using (tends_far m).mul_const (Real.log (Fintype.card m.port))

lemma sheetTransport_small (g : Gen X) {d : ℝ}
    (s : g.Shade a d) (k : OrthonormalRows g.mat) (b : VolumeData)
    {h : ℝ} (hp : 0 < h) (hc : breeze g.portLayout h ≤ b.t) :
    (Fintype.card X : ℝ) * g.fee b h ≤
      g.total b + 9 * d * (a + g.portLayout.rad + b.t) := by
  obtain ⟨Y,_,l,t,n,rfl⟩ := s.expand k
  have c : (far l.portLayout h - h) * Real.log (Fintype.card (X ⊕ Y)) ≤ b.t := by
    rcases isEmpty_or_nonempty (X ⊕ Y) with _|_
    · rw [Fintype.card_eq_zero,Nat.cast_zero,Real.log_zero,mul_zero]; exact b.tpos.le
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr l.surj.dim_bound))
      (sub_nonneg.mpr (le_far ..))).trans hc
  apply (t.led_fee_le b hp).trans
  have tw := (abs_le.mp (t.complements b)).1
  change _ ≤ (led l).total b + 9 * d * (a + l.portLayout.rad + b.t)

  have hd := add_nonneg t.nonneg l.portLayout.rad_nonneg
  linarith only [tw, mul_le_mul_of_nonneg_right n (add_nonneg hd b.tpos.le),
    mul_le_mul_of_nonneg_left (c.trans (le_add_of_nonneg_left hd))
      (Nat.cast_nonneg (Fintype.card (X ⊕ Y)))]
