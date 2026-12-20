/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Cab
public import OAI.NumberTheory.RankCircuits.Assembly.Gauge

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq

section
omit [PlaceAPI]

@[trop_unfold] abbrev deskScale := QS 30000

/-- Needle radius. -/
@[trop_unfold] abbrev thread : ℝˢ := (Q 100000)⁻¹

/-- Thin calibration slot. -/
@[trop_unfold] def Needle (s : Slot) :=
  s.a ≼ 1 ∧ 1 ≼ s.a ∧ s.ell ≼ thread ∧ thread ≼ s.ell ∧ s.t = thread

/-- Low calibration slot in hot return. -/
@[trop_unfold] def Limp (s : Slot) :=
  s.Good (QS 90000) ∧ s.ell ≺ 1 ∧ s.self ≺ s.mu

/-- A mast pointing at standard angle u in slot s. -/
@[internal] def aim (s : Slot) (u : ℝ) : ℤˢ :=
  Pas.drive * Pas.ticks (std u * hsqrt s.a)

theorem aim_zero (s) : aim s 0 = 0 := by
  unfold aim
  rw [show std (0:ℝ) = 0 by standardize; rfl, zero_mul, Pas.ticks_zero, mul_zero]

theorem phase_aim {s} (h : Needle s) (u : ℝ) :
    HasSt (phase s.a (aim s u)) u := by
  unfold aim phase
  push_cast
  rw [mul_comm (Pas.drive:ℝˢ),mul_div_assoc,← Pas.tick_def]
  unfold HasSt
  change _ =ₐ[2] std u
  have p : hsqrt s.a ≠ 0 := by trop
  have e : (Pas.ticks (std u * hsqrt s.a):ℝˢ) * Pas.tick =ₐ[2] std u * hsqrt s.a := by trop
  rw [div_eq_mul_inv]
  simpa [mul_assoc,p] using e.mul_right (show (hsqrt s.a)⁻¹ ≼ₐ[2] 1 by trop)

end


namespace Cab
variable (F : Cab z)

/-- Scalar mast. -/
def rod (s : Slot) (j : ℤˢ) := F.torch.mast s (iconst _ j)

@[legal] theorem legal_rod : Legal F.rod := by unfold rod; legal

theorem rod_zero {s} (h : z.main.Live s) : F.rod s 0 = 1 := by
  unfold rod
  rw [show iconst z.Spect (0:ℤˢ) = 0 by standardize; rfl]
  exact (F.torch.trio h).mast_zero

/-- Motion family with mast gauge u. -/
def frame (s : Slot) (u : ℝ) (p : Param) :=
  F.rod s (aim s u) • F.orbit s (std (p.shear (-u)))

theorem frame_zero {s} (h : z.main.Live s) (p : Param) :
    F.frame s 0 p = F.orbit s (std p) := by
  rw [frame,aim_zero,F.rod_zero h,one_smul,neg_zero,p.shear_zero]


theorem frame_self {s} (h : z.main.Live s) (p : Param) :
    F.frame s p.θ p = F.rod s (aim s p.θ) • F.lamp s (std p) := by
  rw [frame,F.orbit_zero h (by standardize; simp [Param.shear]),
    show std (p.shear (-p.θ)) = HParam.shear (std p) (std (-p.θ)) by standardize; rfl,F.lamp_shear]

/-- Gauge seam. -/
structure Gauges : Prop where
  needle {s} : Needle s → ∀ (u : ℝ) (p : Param) (e : ℝ), 0 < e →
    Gauge (z.torque.body s 0) (F.orbit s (std p)).unitPt (F.frame s u p).unitPt e e
  limp {s} : Limp s → ∃ c : ℝ → ℝ, ∀ (p : Param) (e : ℝ), 0 < e →
    Gauge (z.torque.body s 0) (F.lamp s (std p)).unitPt (F.orbit s (std p)).unitPt
      e (c (Param.J z.rankR p) / e)

end Cab
