/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Slope
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Teeth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096

namespace Rotor
open Stairs

variable {z : Archive} (s : Slot)

/-- Ramp tooth. -/
def tooth (z : Archive) (s : Slot) (x : ℝˢ) :=
  z.main.teeth s (point z.main.G x)

lemma tooth_le (x : ℝˢ) : tooth z s x ≤ s.m z.main.n := by
  refine (z.main.teeth_mono s (point_mem ..).2).trans ?_
  unfold Square.Station.teeth
  standardize
  rw [one_mul]; exact le_rfl

lemma tooth_mono : Monotone (tooth z s) := (z.main.teeth_mono s).comp (point_mono _)

lemma tailored {x y} (h : tooth z s x < tooth z s y) :
    x ≤ y ∧ (((tooth z s y - tooth z s x : ℕˢ):ℝˢ) ≤ s.t*pencilWidth*(y-x+slip) + 2) := by
  unfold tooth at *
  obtain ⟨l,u⟩ := speed ((z.main.teeth_mono s).reflect_lt h)
  refine ⟨l.le, ?_⟩
  have cast {a b : ℕˢ} (e : a ≤ b) : ((b-a:ℕˢ):ℝˢ) = (b:ℝˢ) - a := by
    standardize with e; exact Nat.cast_sub e
  rw [cast h.le]
  have d : (z.main.n : ℝˢ) = pencilWidth := rfl
  have e : Stairs.step z.main.G ≤ slip := by rw [step_of _ (by trop)]; trop
  have a := (z.main.teeth_ceil s (point_mem z.main.G x).1).1
  have b := (z.main.teeth_ceil s (point_mem z.main.G y).1).2
  rw [d] at a b
  have k := mul_le_mul_of_nonneg_left (u.trans (add_le_add le_rfl e))
    (show 0 ≤ s.t*pencilWidth by trop)
  linarith only [a,b,k]


lemma Valid.tooth_slope {m : ℕˢ} {D : Rotor z.Spect m}
    (h : D.Valid s.t) (x : ℝˢ) (i j : z.Spect) :
    tooth z s ((x-haze-D.dye i)/D.a) ≤ tooth z s ((x-D.dye j)/D.a) +
      (hval (D.index i) - hval (D.index j)) := by
  by_contra! lt
  have arith {a b i j : ℕˢ} : a + (i-j) < b → a < b ∧ i ≤ j + (b-a) := by standardize; omega
  obtain ⟨l,r⟩ := tailored s (arith lt).1
  have w := rise h j i (arith lt).2 (sub_nonneg.mpr l) r
  rw [mul_sub, mul_div_cancel₀ _ h.a_pos.ne', mul_div_cancel₀ _ h.a_pos.ne'] at w
  linarith only [w]

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
