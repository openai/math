/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.HParam
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Cold
public import OAI.NumberTheory.RankCircuits.Freeze.Flare

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


/-- Real dimension of the exercised point packet. -/
def _root_.OAI.NumberTheory.RankCircuits.Archive.rankR (z : Archive) : ℝ := z.E.r

section
omit [PlaceAPI]

theorem _root_.OAI.NumberTheory.RankCircuits.Archive.rankR_pos (z : Archive) : 0 < z.rankR :=
  Nat.cast_pos.mpr z.E.r_pos

namespace HParam
variable (E : EC.Env)

@[internal] abbrev dome (p : HParam) : Dome E := p.panel (Dot E)

/-- Chamber distance at dimension r. -/
@[internal] def ρ (r : ℝˢ) (p q : HParam) := hsqrt (p.dsq r q)

theorem ns_dome {p : HParam} (h : NS p) : NS (p.dome E) :=
  ⟨_,panel_near _ h.choose_spec⟩

theorem diagonal (p : HParam) : (p.dome E).Diagonal := by
  standardize
  exact ⟨fun _ => _,rfl⟩

theorem dome_shear (p : HParam) (k) : (p.shear k).dome E = p.dome E := by standardize; rfl

theorem ρ_near {r : ℝˢ} {p q : HParam} {r' : ℝ} {p' q' : Param}
    (hr : HasSt r r') (hp : Near p p') (hq : Near q q') :
    HasSt (ρ r p q) (Param.ρ r' p' q') :=
  ((near_real.mpr (dsq_near hr hp hq)).map Real.continuous_sqrt.continuousAt).almost

end HParam

/-- Origin (Y at v=0). -/
abbrev y₀ : HParam := std (Param.y 0)

theorem dome_y₀ (E) : y₀.dome E = 0 := by
  standardize
  exact congrArg (Panel.mk 0 0) SPD.diagE_zero

end


/-- Cab. Chosen Flare and Air. -/
structure Cab (z : Archive) extends Flare z where
  air : z.Air

namespace Cab
variable (F : Cab z)

/-- VF output at scalar panel. -/
abbrev ret (p : HParam) := F.Y (p.dome z.E)

/-- Scalar-panel slot flag. -/
def lamp (s : Slot) (p : HParam) := (F.ret p).Y s

/-- Scalar synthetic motion, phase (angle w / sqrt s.a). -/
def glide (s : Slot) (w : ℝˢ) := F.torch.swing s F.air.home (iconst _ w)

def move (s : Slot) (w : ℝˢ) (p : HParam) := F.glide s w • F.lamp s p

/-- Motion-family at chamber angle. -/
def orbit (s : Slot) (p : HParam) := F.move s (p.θ * hsqrt s.a) p

@[legal] theorem legal_ret : Legal F.ret := by unfold ret; legal
@[legal] theorem legal_lamp : Legal F.lamp := by unfold lamp; legal
@[legal] theorem legal_glide : Legal F.glide := by unfold glide; legal
@[legal] theorem legal_move : Legal F.move := by unfold move; legal
@[legal] theorem legal_orbit : Legal F.orbit := by unfold orbit; legal

variable {s : Slot} {p : HParam}

theorem dawn_ret (hp : NS p) : Dawn (F.ret p) := F.dawn (p.ns_dome _ hp)

theorem lamp_shear (s) (p : HParam) (k) : F.lamp s (p.shear k) = F.lamp s p := by
  unfold lamp ret
  rw [p.dome_shear]

theorem lamp_box (s) (hp : NS p) : (F.lamp s p).box amplitude :=
  (F.dawn_ret hp).boxY _


theorem move_box (s w) (hp : NS p) : (F.move s w p).box amplitude :=
  (F.lamp_box s hp).move _

theorem orbit_box (s) (hp : NS p) : (F.orbit s p).box amplitude :=
  F.move_box _ _ hp

theorem glide_zero (hs : z.main.Live s) : F.glide s 0 = 1 := by
  have h : Pas.tickMany (iconst z.Spect 0) = 0 := by
    have e := Pas.ticks_zero
    standardize with e
    exact funext fun _ => e
  unfold glide
  rw [Torch.swing_eq, h]
  exact (F.torch.trio hs).move_zero _

theorem move_zero (hs : z.main.Live s) (p) : F.move s 0 p = F.lamp s p := by
  rw [move, F.glide_zero hs, one_smul]

theorem orbit_zero (hs : z.main.Live s) (hp : p.θ = 0) : F.orbit s p = F.lamp s p := by
  rw [orbit, hp, zero_mul, F.move_zero hs]

end Cab
