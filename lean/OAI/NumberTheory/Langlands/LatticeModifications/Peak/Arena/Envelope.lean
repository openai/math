module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterSpectrum

/-!
# A peak chamber's reader envelope

These are raw quotations. For the helix with swaying aperture **the
quotation depends only on the current aperture and vertical coordinates**,
so one may escalate diagonally. The selector only depends on the
outer index. Larger test width pad (frame station `wide`) used for
testing bids. The integrated tester uses station `st`.

Use the same year lamp as in the Wheel for the sum over masks,
but each selector sees its own rescaled factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}


namespace Arena

variable (v : Arena S B)

abbrev Pick := v.turret.Pick
abbrev Years := v.turret.Year I
abbrev machine := v.turret.machine B
abbrev wheel := v.wharf.st
abbrev st := v.turret.station v.wheel
abbrev wide : Station v.Years := { v.st with pad := 1 }

/-- Envelope quoting at each pick. -/
structure Envelope (L : Lamps B) where
  area (t : v.turret.T) (m : v.turret.M t) : ℝ
  pos (t m) : 0 < area t m
  plate (t : v.turret.T) (m : v.turret.M t) (j : ℚ) (f : v.m.Q.Yaw) (k : Bool) : Plate L

namespace Envelope

variable {v} {L : Lamps B} (P : v.Envelope L)

@[instance_reducible]
def spectrum : Spectrum v.machine v.Yaw where
  lamp y := L y.2
  weight y m := P.area y.1 m
  pos _ _ := P.pos ..
  chart y m a k := (P.plate y.1 m (a.1.seq y.1) a.2 k) y.2
  zone := v.m.zone

def bounded :=
  ∃ c, ∀ᶠ t in v.U.f, ∑' m, P.area t m ≤ c

def selection {v : Arena S B} (k : v.Pick) : v.machine.Pick := fun y => k y.1

abbrev office (k : v.Pick) := P.spectrum.pick (selection k)
abbrev lamp (k : v.Pick) := (P.office k).lamp

/-- Chart at any drifting aperture, not just swaying. -/
@[instance_reducible]
def cut (k : v.Pick) (j : v.turret.Aperture) (f : v.m.Q.Yaw) (b : Bool) :
    Plate (P.lamp k) :=
  fun y => (P.plate y.1 (k y.1) (j.seq y.1) f b) y.2

/-- Maximum orders accepted by all picks. -/
@[instance_reducible]
def bids : v.Bids where
  motion φ q := ∀ k, (P.office k).endorsed v.st v.st.Open v.head φ q
  fired b p f := ∀ k, (P.office k).Pays v.st v.st.Open b p f
  apart d := ∀ k, (P.office k).Separates v.st v.st.Open v.head d

theorem approves (k : v.Pick) :
    (P.office k).Approves v.st v.st.Open v.head P.bids where
  motion _ _ h := h k
  fired _ _ _ _ h := h k
  apart _ h := h k

abbrev edict := v.edict P.bids
abbrev reader [Serre.Available.{0}] := P.spectrum.reader v.st.U

/-- Crew of verifiers before summing. -/
def crew [Serre.Available.{0}] : Crew v.machine v.Yaw :=
  fun r => ∃ k, r = (P.office k).reader v.st.U

def Polish :=
  P.spectrum.Laws selection P.edict

theorem summable (h : P.bounded) : P.spectrum.Summable selection v.st.U where
  bounded := by
    obtain ⟨c, h⟩ := h
    exact ⟨c, ((UFrame.prodFst _ _).tendsto.eventually h)⟩
  split {_} := (v.turret.split v.wheel.U).mpr

/-- Restrict a picker plate to an outer layer. -/
@[instance_reducible]
def layer {k : v.Pick} (Q : Plate (P.lamp k)) (t : v.turret.T) : Plate L :=
  fun i => Q (t,i)

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
