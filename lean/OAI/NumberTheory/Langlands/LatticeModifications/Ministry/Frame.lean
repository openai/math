module

public import OAI.NumberTheory.Langlands.Mask.Tiny
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret

/-!
# Frames for peak calendars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter Peak

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {Ω : Worth.Mask S} {R : Turret}

/-- Attaches a mask, with an area, to each cell. -/
structure Frame (Ω : Worth.Mask S) (R : Turret) where
  n (t : R.T) : ℕ
  mask (t : R.T) (m : R.M t) : Worth.Mask S
  area (t : R.T) (m : R.M t) : ℝ
  pos (t m) : 0 < area t m

namespace Frame
variable (f : Frame Ω R)

/-- The mask for a pick, as a function of the outer date. -/
abbrev spot (k : R.Pick) (t : R.T) := f.mask t (k t)

/-- Bounded total area. -/
def Bounded := ∃ c, ∀ᶠ t in R.U.f, ∑' m, f.area t m ≤ c

structure Good : Prop where
  mass (t m) : f.area t m = Worth.mass Ω (f.mask t m)
  late : Tendsto f.n R.U.f atTop
  tiny (k : R.Pick) : Tendsto (f.spot k) R.U.f (Mask.lit (Worth.mass Ω) (Mask.bits Ω))

end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
