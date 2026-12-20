module

public import OAI.NumberTheory.ShaFiniteness.Activation.Offset
public import OAI.NumberTheory.ShaFiniteness.Activation.Pulse
public import OAI.NumberTheory.ShaFiniteness.Activation.Uncolored
public import OAI.NumberTheory.ShaFiniteness.Activation.Critical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR

namespace Activation.Scene

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)


variable (w : Workshop d (scale c.q)) (J : ArchKit d.arena)

/-- Approximate torsion endpoint estimate on the whole slot. We permit
exceptional branches with arbitrary substitute operators and shifts. -/
def AtEnds (Y : c.Flag) : Prop :=
  ∀ (s : Switch d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (F : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ F.card →
    (∀ σ, Eligible d.n c.l.safe (X σ)) →
    (∀ σ ∈ F, ∃ t, Endpoint w J c.l s σ t (X σ) ∧
      G σ = perm d c.l σ * c.l.shift (fun m => -(∑ i, s.β i m • t i))) →
    dist (unwarp (c.P.act X) Y) (c.P.route G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)

/-- Approximate invariance under all paths. -/
def AtPaths (x : c.Flag) : Prop :=
  ∀ (s : Switch d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, Close w J c.l s (X σ) (X' σ)) →
    gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2*A)

variable [PriceTheory]

structure Primer (N : ℕ) [NeZero N] (Y Z : c.Flag) : Prop where
  pulse : c.Pulse Y
  correlation : (actSlot c.q).width ≤ pair (clip Y (-C0) C0) (c.showFlag (c.S.meter.f u c.l.y))
  ends : c.AtEnds w J (clip Y (-C0) C0)
  close : dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)
  simple : Simple Z
  cap : InCap (-C0) C0 Z
  mask (t) : c.S.Mask c.slot (cut Z t)
  fresh (t) : c.P.Fresh w.probe (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t, c.Uncolored I (cut Z t)
  cost : tally c.critical.balance Z (-C0) C0 ≤ scale c.q * u.X
  paths : c.AtPaths w J (cadd Z (c.offset w N))

end Activation.Scene

class PrimerTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  primer {E : Geo} {u : Param} {d : ActData E u} (c : Activation.Scene d)
    (w : Workshop d (scale c.q)) (J : ArchKit d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * A) ≤ N)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end OAI.NumberTheory.ShaFiniteness
