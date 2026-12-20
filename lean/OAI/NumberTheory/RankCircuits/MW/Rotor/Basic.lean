/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Inbox

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]

/-- Parameters for interpolation at nominal EC leakage price `η`.
The master grid size should outrun all powers of the working precision.
The interpolation conclusion is obtained through the coarser scale `b`. -/
structure Rotor (C : Cabinet) (S : Stage C.z) where
  b : Scale
  η : ℝˢ
  below : b < S.r
  price : 0 < η ∧ b.Tiny η ∧ S.r.Mod η⁻¹
  grid : 1 ≺ₐ[S.r.v] (Igneous.masterN C.E : ℝˢ)

namespace Rotor

namespace Hints
attribute [scoped trop_trigger η] price
end Hints
open scoped Hints

variable {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

/-- Client precision, in residue scalars. -/
def B := C.G.res R.b.v
/-- Price multiplier `1/(2η)`. -/
def p := C.G.res (1/(2*R.η))

theorem b_info : R.B = C.G.res R.b.v ∧ R.b < S.r := ⟨rfl,R.below⟩

namespace Hints
attribute [scoped trop_trigger B] b_info
attribute [scoped trop_trigger b] below
attribute [scoped trop_unfold] p
end Hints

/-- EC charge: η times canonical height in pricing units. -/
@[internal] def q (z : Ink) : ℝˢ := R.η * tint C.E z / S.N

/-- EC charge residue. -/
def charge (z : Ink) := S.clip (R.q z)

structure Mark (z : Ink) : Prop where
  paint : Paint C.E z
  small : R.b.Mod (R.q z)

/-- Blue joules. -/
def energy (x : C.Loop) (t : Test C.E) (F : S.V.Flag) :=
  R.p * C.fee S.s F (C.probe x t)


def pulse (x : C.Loop) (b : Bool) :=
  R.energy x (standardTest _ (std b))

def Cap (c : ℝˢ) := 0 ≤ c ∧ R.b.Mod c

/-- Height and both pulses are moderate at client precision. -/
structure Ready (x : C.Loop) (F : S.V.Flag) : Prop where
  height : S.height F ≼ₐ[R.B] 1
  pulse (b : Bool) : R.pulse x b F ≼ₐ[R.B] 1


@[legal] theorem legal_charge : Legal R.charge := by unfold charge; legal
@[legal] theorem legal_energy : Legal R.energy := by unfold energy; legal
@[legal] theorem legal_pulse (x b) : Legal (R.pulse x b) := by unfold pulse; legal

theorem high : 0 < R.p ∧ 1 ≺ₐ[R.B] R.p ∧ R.p ≼ₐ[S.D.r] 1 := by rtrop
theorem pos : 0 < R.p := R.high.1

theorem energy_nn (x t F) : 0 ≤ R.energy x t F :=
  mul_nonneg R.pos.le (C.nn ..)
theorem pulse_nn (x b F) : 0 ≤ R.pulse x b F := R.energy_nn ..

theorem q_nn (z) : 0 ≤ R.q z := by unfold q; trop

variable {R} {z : Ink}
theorem Mark.eq (h : R.Mark z) :
    R.charge z = C.G.res (R.q z) := S.clip_eq (by trop only [h.small,R.below])
theorem Mark.le (h : R.Mark z) :
    0 ≤ R.charge z ∧ R.charge z ≼ₐ[R.B] 1 := by
  rw [h.eq]; rtrop only [R.q_nn z,h.small]

theorem Mark.main (h : R.Mark z) : Main C.E z := h.paint.main

theorem Mark.mod (h : R.Mark z) : S.r.Mod (tint C.E z / S.N) := by
  have := h.small; unfold q at this; trop


theorem Mark.quiet (h : R.Mark z) (x : C.Loop) : C.Quiet S.k.f (C.lamp x z) :=
  C.quiet_lamp x h.main (by trop only [h.mod])
theorem Mark.works (h : R.Mark z) (x : C.Loop) : C.Works (C.lamp x z) :=
  C.works_lamp x h.main (by trop only [h.mod])

@[simp] theorem q_neg : R.q (-z) = R.q z := by simp [q]
@[simp] theorem charge_neg : R.charge (-z) = R.charge z := by simp [charge]

theorem Mark.neg (h : R.Mark z) : R.Mark (-z) := ⟨h.paint.neg, by simpa using h.small⟩

theorem q_add (R : Rotor C S) (z w) : R.q (z+w) ≤ 2*(R.q z + R.q w) := by
  unfold q
  cash only [tint_add C.E z w,R.price.1,S.N_pos]

theorem Mark.add (h : R.Mark z) {w} (k : R.Mark w) : R.Mark (z+w) :=
  ⟨h.paint.add k.paint,by trop -triggers only [h.small,k.small,R.q_nn (z+w),R.q_add z w]⟩

theorem Mark.sub (h : R.Mark z) {w} (k : R.Mark w) : R.Mark (z-w) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

variable (R)
@[simp] theorem q_zero : R.q 0 = 0 := by simp [q]
theorem mark_zero : R.Mark 0 :=
  ⟨(seed_zero _).paint,by rw [R.q_zero]; trop -triggers⟩
@[simp] theorem charge_zero : R.charge 0 = 0 := by simp [R.mark_zero.eq]
