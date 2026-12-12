module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.Surgery.Drilling.TaperProfiles

/-!
The radial and angular components of the coframe interpolating between the flat
corner and the standard disk bundle.
-/

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.TorusCap Profiles
open scoped Real

/-- The coframe coefficients along the path at radius `r`. -/
@[no_expose] def profile (R t r : ℝ) : DiskBundle.Radial where
  mer := (1 - blend t r) * (2 * π * r) + blend t r * DiskBundle.profile .old r
  vol := axial R t r
  frame := Profiles.frame R t r

theorem profile_def (R t r : ℝ) :
    profile R t r = {
      mer := (1 - blend t r) * (2 * π * r) + blend t r * DiskBundle.profile .old r
      vol := axial R t r
      frame := Profiles.frame R t r
    } := by rfl

/-- The taper path of coframes. -/
def solder (R t : ℝ) (w : ℂ × CoreTorus) : DiskBundle.Vec →L[ℝ] E4 :=
  (profile R t ‖w.1‖).coframeMap w

/-- Flat corner coefficients in the cap coordinates. -/
def flatProfile (R r : ℝ) : DiskBundle.Radial where
  mer := 2 * π * r
  vol := 1
  frame := flatMatrix R

/-- Flat corner coframe in the cap coordinates. -/
def flat (R : ℝ) (w : ℂ × CoreTorus) : DiskBundle.Vec →L[ℝ] E4 :=
  (flatProfile R ‖w.1‖).coframeMap w

theorem flatMatrix_apply (R : ℝ) (v : ℝ × ℝ) :
    flatMatrix R v = (Real.exp (-R) / 40) • (8 * v.1 - 21 * v.2, -(3 * v.1) + 8 * v.2) := by
  ext <;> simp [flatMatrix, corner, entryMatrix] <;> ring

end Yamabe.Surgery.Drilling.Taper

end

end OAI
