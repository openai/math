module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Frame
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Base

/-! # Weak completion mode attached to a rigid cohomology base -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Base

variable (B : Base)

/-- Weak completion first using coefficients in the DVR of definition,
then inverting p. -/
def frame : Frame B.O B.K where
  p := B.p
  coeff := B.ι.range
  full := False
  den := Submonoid.powers B.p
  ι := B.η
  loc := B.loc

theorem frame_p : B.frame.p = B.p := rfl
theorem frame_coeff : B.frame.coeff = B.ι.range := rfl
theorem frame_not_full : ¬ B.frame.full := id
theorem frame_den : B.frame.den = Submonoid.powers (B.p : B.O) := rfl
theorem frame_ι : B.frame.ι = B.η := rfl

theorem frame_S {A : Type} [CommRing A] (τ : B.O →+* A) :
    B.frame.S τ = (τ.comp B.ι).range := by
  rw [Frame.S_weak _ B.frame_not_full, frame_coeff, RingHom.map_range]

theorem Map.compatible {B B' : Base} (f : B.Map B') :
    B.frame.Compatible B'.frame f.onO f.onK where
  comm := f.commη
  dvd := by rw [frame_p, frame_p, f.p_eq]
  full h := h
  coeff _ := by
    rw [frame_coeff, frame_coeff, RingHom.map_range, f.commι]
    rintro x ⟨x, rfl⟩
    exact ⟨_, rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Base
