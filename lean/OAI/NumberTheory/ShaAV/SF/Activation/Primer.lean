module

public import OAI.NumberTheory.ShaAV.SF.Activation.Offset
public import OAI.NumberTheory.ShaAV.SF.Activation.Pulse
public import OAI.NumberTheory.ShaAV.SF.Activation.Uncolored
public import OAI.NumberTheory.ShaAV.SF.Activation.Critical

/- Modified from ShaFiniteness.Activation.Primer; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

namespace Activation.SceneV

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

variable (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)

/-- Behavior required on non-exceptional branches: usual torsion
endpoint, or a dummy exchange where we can ignore a shift. -/
def EndMove (s : SwitchV d.arena c.M) (σ : d.script.Br) (X : d.script.R)
    (g : Gate) : Prop :=
  (∃ t, EndpointV w J c.l s σ t X ∧
    g = permV d c.l σ * c.l.shift (fun m => -(∑ i, s.β i m • t i))) ∨
  (X = Op.gate c.l.dummyGate ∧ ∃ f, g = c.l.shift f * c.l.dummyGate)

/-- Approximate torsion endpoint estimate on the whole slot. We permit
exceptional branches with arbitrary substitute operators and shifts. -/
def AtEnds (Y : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (F : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ F.card →
    (∀ σ, Eligible d.n c.l.safe (X σ)) →
    (∀ σ ∈ F, c.EndMove w J s σ (X σ) (G σ)) →
    dist (unwarp (c.P.act X) Y) (c.P.route G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)

/-- Approximate invariance under all paths. -/
def AtPaths (x : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, CloseV w J c.l s (X σ) (X' σ)) →
    gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2*A)

variable [PriceTheory]

/-- Slot-level preparation of seed Y and bounded simple flag Z. -/
structure Primer (N : ℕ) [NeZero N] (Y Z : c.Flag) : Prop where
  pulse : c.Pulse Y
  correlation : (actSlot c.q).width / u.Y ≤
    pair (c.P.route (permV d c.l) (clip Y (-C0) C0)) (c.showFlag (c.S.meter.f u.base c.l.y))
  ends : c.AtEnds w J (clip Y (-C0) C0)
  close : dist Z (clip Y (-C0) C0) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)
  simple : Simple Z
  cap : InCap (-C0) C0 Z
  mask (t) : c.S.Mask c.slot (cut Z t)
  fresh (t) : c.P.Fresh w.probe (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t, c.Uncolored I c.l.mark.bits (cut Z t)
  cost : tally c.critical.balance Z (-C0) C0 ≤ scale c.q * u.X
  paths : c.AtPaths w J (cadd Z (c.offset w N))

end Activation.SceneV

class PrimerTheoryV [TapeTheory] [FlagTheory.{1}] [PriceTheory] : Prop where
  primer {u : ParamV} {d : ActDataV u} (c : Activation.SceneV d)
    (w : WorkshopV d (scale c.q)) (J : ArchKitV d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * A) ≤ N)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end OAI.NumberTheory.ShaFiniteness
