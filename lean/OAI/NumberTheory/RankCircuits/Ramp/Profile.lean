module

public import OAI.NumberTheory.RankCircuits.Ramp.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp


open NSA Growth ScaleSeq Igneous

structure Profile where
  speed2 : ℝˢ
  sq : ℝˢ ⟶ᵢ ℝˢ
  normalized : speed2 - 1/2 ≺ 1
  nonneg (z) : 0 ≤ sq z
  upper (z) : sq z ≤ speed2*z^2
  lower (z) : speed2*z^2 - 10000*z^4/span^2 ≤ sq z
  even (z) : sq (-z) = sq z

namespace Profile

variable (p : Profile)

@[simp] theorem sq_zero : p.sq 0 = 0 := by cash [p.nonneg 0, p.upper 0]

@[trop_trigger speed2] theorem speed_bound : 0 ≤ p.speed2 ∧ p.speed2 ≤ 1 := by
  trop [p.normalized]

theorem le_sq (z) : p.sq z ≤ z^2 := by cash [p.upper z,p.speed_bound]

private def clip (s : ℝˢ) (f : ℝˢ ⟶ᵢ ℝˢ) : ℝˢ ⟶ᵢ ℝˢ :=
  ★[u:=span](fun z => max (max 0 (s*z^2 - 10000*z^4/u^2)) (min (s*z^2) (f |z|)))

private theorem clip_eq (s : ℝˢ) (f : ℝˢ ⟶ᵢ ℝˢ) (z) :
    clip s f z = max (max 0 (s*z^2 - 10000*z^4/span^2)) (min (s*z^2) (f |z|)) := by
  unfold clip; standardize; rfl


variable (s : ℝˢ) (h : s - 1/2 ≺ 1) (f : ℝˢ ⟶ᵢ ℝˢ)

@[no_expose] def fromClip : Profile where
  speed2 := s
  sq := clip s f
  normalized := h
  nonneg z := by rw [clip_eq]; cash
  upper z := by
    have : 0 ≤ s := by trop
    rw [clip_eq]
    exact max_le (max_le (by cash) (sub_le_self _ (by trop))) (min_le_left ..)
  lower z := by rw [clip_eq]; exact (le_max_right ..).trans (le_max_left ..)
  even z := by rw [clip_eq,clip_eq,abs_neg,neg_sq,show (-z)^4=z^4 by ring]

theorem fromClip_sq (z) :
    (fromClip s h f).sq z = max (max 0 (s*z^2 - 10000*z^4/span^2)) (min (s*z^2) (f |z|)) :=
  clip_eq ..

end Profile

end OAI.NumberTheory.RankCircuits.Ramp
