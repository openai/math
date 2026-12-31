module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Ticket offices

Bundles of basic hypotheses to operate tickets (in particular to defer).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}

/-- A venue in working order. -/
structure Staffed (W : Venue M) : Prop where
  finite : Finite κ
  bound : ∃ d, W.P.Bench d

/-- License to sell tickets. -/
structure License (W : Venue M) (L : Lab ι) (p : Route ι κ) : Prop extends W.Staffed where
  localFinite : Finite ι
  safe : p.Safe L M

/-- Quotes along a pair of routes. -/
abbrev Leg (V : Venue M) (W : Venue N) (L : Lab ι)
    (p : Route ι κ) (q : Route ι ν) (G : V.C ⟶ W.C) (r : ℝ) : Prop :=
  ∀ ⦃z⦄, z ∈ L.ctube → V.P.Quotes W.P G.obj (p z) (q z) r

variable {V : Venue M}

theorem staffed [Finite κ] {d} (v : V.P.Bench d) : V.Staffed :=
  ⟨‹_›, _, v⟩

namespace Staffed

def degree (v : V.Staffed) : ℕ := v.bound.choose

theorem bench (v : V.Staffed) : V.P.Bench v.degree := v.bound.choose_spec

theorem license [Finite ι] (v : V.Staffed) {p : Route ι κ} (s : p.Safe L M) :
    V.License L p := ⟨v,‹_›,s⟩

theorem here (v : V.Staffed) : V.License M (.id κ) :=
  ⟨v,v.finite,(Route.enters_id M).toSafe⟩

end Staffed

variable {W : Venue N} {p : Route ι κ} {q : Route κ ν}

theorem License.restrict [Finite ι] (w : W.License M q) (s : p.Safe L M) :
    W.License L (q.comp p) :=
  w.toStaffed.license (w.safe.comp s)

theorem License.comp (w : W.License M q) (v : V.License L p) :
    W.License L (q.comp p) :=
  have := v.localFinite
  w.restrict v.safe

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
