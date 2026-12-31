module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase

/-!
# Current pulse over a signed receipt

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology
open scoped Ac

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

def lock (v : Arena S B) (f : Region v.machine) (Y : v.Years → Tokens)
    (y : v.Years) : Slip v.machine y :=
  ticket v.machine y (f y) (Y y)

def root (v : Arena S B) (f : Region v.machine) (Y : v.Years → Tokens)
    (y : v.Years) :=
  (v.lock f Y y).root

namespace Envelope

variable (P)

/-- Candidate signed word for pulsing at combined tag. -/
structure Copy (m : v.Years → Marker) (b : v.FareTag) (Y : v.Years → Tokens) : Prop where
  zero : b.width = 0
  term : P.edict.TermOK ⟨Y,b⟩
  ink : Inked v.st m Y

end Envelope

namespace Appointment.Vehicle

theorem harbor [HarborCore] (h : a.Vehicle) (u : v.Pick) :
    Harbor v.st (P.office u) v.head := by
  obtain ⟨_,w⟩ := h.ward u
  exact HarborCore.harbor w h.bond.basic.heading

theorem riches (h : a.Vehicle) : Wealth v.machine := by
  let u : v.Pick := fun _ => Classical.ofNonempty
  obtain ⟨_,w⟩ := h.ward u
  exact w.wealth

theorem furnished (h : a.Vehicle) (u : v.Pick) (y) :
    Furnished (P.lamp u y) := by
  obtain ⟨_,w⟩ := h.ward u
  exact (w.full y).toFurnished

end Appointment.Vehicle

namespace Envelope

variable {m : v.Years → Marker} {b : v.FareTag} {δ : v.Noise}
  {Y : v.Years → Tokens} {f : Region v.machine}

lemma Copy.ticket (p : P.Copy m b Y) (veh : a.Vehicle) (bank : BankZone v.st.U f) :
    Auth v.st Y (v.lock f Y) ∧
    ∀ᶠ y in v.st.U.f, (v.lock f Y y).Supported (f y) := by
  have e : ∀ᶠ y in v.st.U.f, 0 ≤ (Y y).width := by
    rw [← p.zero]
    exact p.term.toWordTag.approaches_word.le
  have r := (e.and bank).mono fun y g => ticket_spec (veh.riches y) g.2 g.1
  exact eventually_and.mp r

lemma Copy.root (p : P.Copy m b Y) (auth : Auth v.st Y (v.lock f Y)) :
    v.Post b m (v.root f Y) := by
  have sub : ∀ᶠ y in v.st.U.f, v.root f Y y ⊆ Y y :=
    Filter.Eventually.mono auth fun _ e => e.principal.subset
  have w : ∀ᶠ y in v.st.U.f, (Y y).width = b.year y := p.term.width
  exact {
    allowed := p.term.usage.toAllowed.mono sub
    trim := Turret.buffered_out (p.term.usage.spare.roleSpare.mono sub)
    width := (w.and auth).mono fun _ e => e.2.principal.width.trans e.1
    ink := (Filter.Eventually.and auth p.ink).mono fun _ e =>
      ⟨e.1.principal.plain, principal_marked e.1.principal e.2.1, e.2.2⟩
  }

/-- Current checks at the ordinary root yield approval of each pulse factorizing through
good root bids (in particular we ask for explicit year budget). -/
lemma Current.switch [HarborCore]
    (h : P.Current m b δ) (veh : a.Vehicle) (p : P.Copy m b Y)
    (auth : Auth v.st Y (v.lock f Y)) (g : Pulse v.machine Y)
    (uses : (Pulse.shot g).Uses v.st.U P.edict.region)
    (bid : ∀ u : v.Pick, ∃ z : TokensBid (v.root f Y), P.GoodBid b δ u z ∧
      ∀ᶠ y in v.st.U.f, g y (u y.1) = coins z y ≫ₐ (v.lock f Y y).map (Y y)) :
    P.edict.Switch b g := by
  refine ⟨?_, uses, Filter.Eventually.of_forall fun _ _ _ _ => trivial⟩
  intro q eq u
  refine (veh.harbor u).pulse g b ?_ q eq
  obtain ⟨z,r,w⟩ := bid u
  exact ⟨le_of_eq p.zero.symm, p.term.usage.toAllowed,
    ⟨p.term.usage.spare.roleSpare,p.term.usage.regular⟩, p.term.toWordTag,
    v.lock f Y, auth, coins z, w, h.check u z (p.root auth) r⟩

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
