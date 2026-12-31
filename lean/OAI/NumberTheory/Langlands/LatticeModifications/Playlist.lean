module

public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.LatticeModifications.Knob

/-!
# Playlist for reading arithmetic windows at finite durations

We spell out actual (not straightened) physical played waveforms at the
evaluations and put them back on the local register, as regular states.
These are for finite versions of pressure supplementing the main recession
formulation. Here are the **recipes** and the proposition saying that
the local construction realizes them with negligible distance error
from the straightened trajectory.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter EN Lab Compression ArithmeticIntersections Arith

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {m : Micro} {l : m.Leaf}

namespace Choir

variable {G : Geo K} (Q : Choir R G p) (u : Tuner)

/-- Actual played state + thermal accompaniment (before straightening).
Time parameter is the actual row time.
-/
def clip (x : Chip) (S : h.Songs p m l) (r : h.Row m l) (t : ℝ) :
    State G (h.rowLab R x m l r) :=
  let w := h.rate x m l r
  repeated (
    played (Q.model w) (h.msg u m l r) (S r).Λ (S r).M t ⊗ₑ
    m.thermals (R := R) (G := G) _ t w)

/-- Assembled trajectory, with pilot chosen by thermal recipe. -/
def player (H : Geo finiteKit) (x : Chip) (S : h.Songs p m l) (t : ℝ) :
    State G (h.leafLab R x m l) :=
  anchor G _ (h.knob u H x m l * (m.M^2*t)) ⊗ₑ
    tensPi (Parts.pack _) fun r => Q.clip u x S r (x.leafAmp m l * (m.M^2*t))

end Choir

namespace Festival

variable {B : Base} {T : PlaceTower} [HaveSys] [LengthComplete B.R.G]
  (f : Festival B T R)

/-- Regular local recording of the played waveform. -/
def recorded (x : Chip) (S : h.Songs p m l) (t : ℝ) :
    State (f.sky.loc (B.prime p)) (h.leafLab R x m l) :=
  Classical.epsilon fun a => f.sky.reg a ∧ ∀ e,
    f.sky.eval e a = (f.choir e).player f.tuner (f.sky.gen.pull (R 1)) x S t

structure Plays (k : ℕ) (x : Chip) (S : h.Songs p m l) (t : ℝ) : Prop where
  reg : f.sky.reg (f.recorded x S t)
  eval (e) : f.sky.eval e (f.recorded x S t) =
    (f.choir e).player f.tuner (f.sky.gen.pull (R 1)) x S t
  error (e) :
    dist (f.sky.eval e (f.recorded x S t))
      ((((f.choir e).vibe f.tuner S).voltage x).point t) ≤ t / m.M^k

/-- Regularity and error through tier. Clears the epsilon in recorded,
identifying played states actually on the evaluation. -/
def Recorded (p : Nat.Primes) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) (x : Chip) (k : ℕ),
    ∀ᶠ m in comap Micro.M atTop, ∀ l (S : h.Songs p m l), S.Clear →
      ∀ t, 0 ≤ t → f.Plays k x S t

end Festival

end OAI.NumberTheory.Langlands.LatticeModifications
