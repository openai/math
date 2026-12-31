module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRegister
public import OAI.NumberTheory.Langlands.LatticeModifications.Width.API

/-!
# The immutable messages

Scanner and worker hardware as in `rates:design`, `shell:active`,
`rates:resolutions`.
A tuner, holding width kits and a sufficiently large integer for
smoothing, is installed once throughout.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression

/-- Global bit settings. -/
structure Tuner where
  /-- Reciprocal δ, a smoothing parameter. -/
  d : ℕ+
  width (ι : Type) [Fintype ι] : Width ι

namespace Tuner

variable (t : Tuner) (m : Micro)

/-- Smoothing scale. -/
def scale : Scale := ⟨t.d, m.smoothQ⟩

variable (ι : Type) [Fintype ι]

/-- Room to sample within the bit budget. -/
def Fits : Prop := exp ((t.width ι).C * m.lg ^ 102) ≤ (2 : ℝ) ^ m.bits

/-- Width sample (normalized). -/
def sample : m.sampleLab → V ι :=
  Classical.epsilon fun v =>
    (t.width ι).Fine v (exp (-(m.lg ^ 102))) ∧ ∀ i, ‖v i‖ ≤ (t.width ι).C * (m.lg ^ 102)^2

lemma sample_spec (hf : t.Fits m ι) :
    (t.width ι).Fine (t.sample m ι) (exp (-(m.lg ^ 102))) ∧
    ∀ i, ‖t.sample m ι i‖ ≤ (t.width ι).C * (m.lg ^ 102)^2 :=
  Classical.epsilon_spec ((t.width ι).exists_sample _ _
    (one_le_pow₀ m.lg_gt.le) (by simpa [Micro.sampleLab, Lab.ofFinite]))

/-- Base message (no shift). -/
def base (i : m.sampleLab) : V ι :=
  m.bandwidth • t.sample m ι i

end Tuner

namespace Chassis

variable {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) (m : Micro)

/-- Positive pulse adjustment of the base message (negate on a false bit). -/
def kick : ∀ l (r : h.Row m l), V (h.Axis m l r)
  | none, .inl i => fun a => if a = h.src i then m.pulse else 0
  | none, .inr _ => 0
  | some _, _ => 0

/-- Smooth axis, if any. -/
def smooth : ∀ l (r : h.Row m l), Option (Smooth (h.Axis m l r) m.msgLab)
  | none, .inl i => some ⟨h.dst i, t.scale m, Prod.fst⟩
  | none, .inr _ => none
  | some _, _ => none

/-- The physical message. -/
def msg (l) (r : h.Row m l) : Msg (h.Axis m l r) Unit m.msgLab where
  σ := h.blur m l r
  smooth := h.smooth t m l r
  m i :=
    (t.base m _ i.2 + if i.1 then h.kick m l r else -h.kick m l r,
     ())

lemma bit_of_smooth (l) (r : h.Row m l) {s} (e : h.smooth t m l r = some s) :
    s.bit = Prod.fst := by
  cases l with
  | none =>
    cases r with
    | inl =>
      rw [smooth] at e
      rw [← Option.some.inj e]
    | inr => cases e
  | some => cases e

lemma msg_valid (l) (r : h.Row m l) : (h.msg t m l r).Valid := by
  refine ⟨h.blur_pos m l r, fun s e => ?_⟩
  rw [Smooth.Fair, h.bit_of_smooth t m l r e]
  let f (b : Bool) : {i : m.msgLab // i.1 = b} ≃ m.sampleLab :=
    { toFun i := i.1.2
      invFun j := ⟨(b,j), rfl⟩
      left_inv i := Subtype.ext (Prod.ext i.2.symm rfl)
      right_inv _ := rfl }
  exact Nat.card_congr ((f true).trans (f false).symm)

end Chassis

end OAI.NumberTheory.Langlands.LatticeModifications
