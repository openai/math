module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Month.Valid.VehicleDuty
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vacancy
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelCaps

/-!
# Peak vehicle: annual ward

Vehicle motion proofs use two assumption bundles:

* Motor: output of annual construction here (ground assumptions).
* Passenger: also the supplied warrant and ramp assumptions.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B}

structure Motor (a : Appointment P) : Prop where
  good : v.m.Good
  lanes : v.m.HasLanes
  aboard : Aboard v.wheel L
  pad : 0 < v.wheel.pad
  month (k : v.Pick) : (a.month k).Valid
  basic : P.edict.Basic
  ward (k : v.Pick) : ∃ C, Ward v.st (P.office k).duo v.head C
  harbor (k : v.Pick) : Harbor v.st (P.office k) v.head
  insured : a.Insured
  polish : P.Polish

structure Passenger (a : Appointment P) (i : v.Ramp x) (c : Caller x L) : Prop
    extends Motor a where
  ramp : v.m.IsRamp i.map
  wharf : WharfLe x.wharf v.wharf
  heading : x.edict.head.Valid x.F
  adjusted : x.edict.st.Adjusted
  vacancy : VacancyLift x.edict.st v.wheel L
  calls : c.Calls v.mask
  noon : c.Noon
  escort (k : v.Pick) : Escort (a.month k) i c

lemma motor_year [Bakery.Kit] [OpenWater] [HarborCore] {n : ℕ}
    (h : a.Valid n) (l : v.m.HasLanes) :
    Motor a := by
  have b : P.edict.Basic := ⟨Wheel.basic h.basic, h.mount.valid l _⟩
  have p : 0 < v.wheel.pad := zero_lt_one.trans_le h.pad
  have w (k) : ∃ C, Ward v.st (P.office k).duo v.head C :=
    ⟨_, (h.month k).standsWard h.mount l
      (Wheel.picker_anchor h.aboard p _ k le_rfl)
      (fun _ _ active valid x =>
        let s := Wheel.banded (h.month k) active valid
        ⟨s.protect h.aboard p x, s.tight h.aboard p x⟩)⟩
  exact {
    good := h.mount
    lanes := l
    aboard := h.aboard
    pad := p
    month := h.month
    basic := b
    ward := w
    harbor k :=
      let ⟨_, ward⟩ := w k
      HarborCore.harbor ward b.heading
    insured := {
      reckon k :=
        let ⟨_, ward⟩ := w k
        HarborCore.reckon ward.toAnchor
      quote k := (h.month k).quote h.mount l
    }
    polish := ⟨P.summable h.budget, fun k =>
      let ⟨_, ward⟩ := w k
      (HarborCore.write ward b (P.approves k)).laws⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
