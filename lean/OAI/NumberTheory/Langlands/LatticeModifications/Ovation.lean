module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
import OAI.NumberTheory.Langlands.LatticeModifications.Sunset.Evening

/-!
# Ovation

At the assembly Census we can choose not only approved crowns, but
approved crowns backed by actual Bonfires. Moreover this works at a level
high enough to directly use their opposite-port polarization rule with
opposite frame level one; and if one wishes one can also start from **any**
Bonfire and get an approved crown aligned with *that* Bonfire.

This doesn't change the assembly Census itself. Results at **all** approved
crowns thus apply to these Bonfire-backed crowns as well; when instead producing
an approved crown and needing this extra information, check in applications
that this is preserved/chosen.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}


section

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g}

/-- Bonfire backing. -/
def Crown.Laureate (k : Crown D) : Prop :=
  ∃ (o : (D.rattle k.opens).Spark D.A) (b : (D.rattle k.opens).Bonfire o),
    k.Aligned b.f.toHdr

def Census.festival (c : Census) : Census where
  min := c.min
  accept k := c.accept k ∧ k.Laureate

/-- Floor criterion from the Bonfire polarization rule with target level 1. -/
def Opera.gallery : Threshold := fun {R} _ => max 4 (R.n + 3)

end

namespace Census

structure Ovation (c : Census) : Prop where
  basic : c.Basic
  festival : c.festival.Basic
  grafts : c.Grafts guild
  gallery {R : Roster} (S : Shape R) : Opera.gallery S ≤ c.min S

variable {c : Census}

theorem ovation (basic : c.Basic) (grafts : c.Grafts guild)
    (bonfire : ∀ R, BonfireAPI R)
    (gallery : ∀ {R : Roster} (S : Shape R), Opera.gallery S ≤ c.min S) :
    c.Ovation := by
  refine ⟨basic, ⟨?_, fun h => basic.high h.1⟩, grafts, gallery⟩
  intro F _ _ S p l I _ _ g D opens hi
  obtain ⟨k, approved⟩ := basic.issue D opens hi
  obtain ⟨o, valid⟩ := D.spark opens
  let := bonfire (l.roster I)
  obtain ⟨b⟩ := BonfireAPI.exists_bonfire _ _ k.epoch.body o valid
  obtain ⟨m, ok, _, align⟩ := grafts approved b.accept
  exact ⟨m, ok, o, b, align⟩

end Census

/-- Availability of ensembles and doubly-backed tables at a scope. -/
structure Opera.Applause (l : S.Scope p) (c : Census) : Prop where
  ensemble : Ensemble l c
  tables (s : Sunset l) : l.moon c.min ≤ s.floor →
    ∃ b : s.Tables, b.Enamel c ∧ b.Enamel c.festival

lemma Census.Ovation.applause {c : Census} (h : c.Ovation)
    {l : S.Scope p} [Bunker.EstateAPI l.ground]
    (portrait : (l.setting Unit).Portrait) :
    Opera.Applause l c where
  ensemble := ⟨h.basic, portrait, fun fit ok => Crown.worthy _ ok fit⟩
  tables s hi := by
    obtain ⟨b, hb⟩ := s.tables h.festival hi
    refine ⟨b, b.enamel ?_ hb.call, hb⟩
    intro q h fit div
    obtain ⟨k, ok, eq⟩ := hb.from_crown q h fit div
    exact ⟨k, ok.1, eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications
