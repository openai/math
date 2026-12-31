module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks

/-!
# Clearing by trials

Overall criterion for good testers: a crew of verified readers,
sufficient for clearing-column tests; rises; switching.

The clearing trials for a source term use a sequence of displacement
tags. We can use **internal** stamped contexts, universally after any
fixed reserve, approaching these shifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I}

abbrev Crew (M : Machine I) (D : Type) :=
  Reader M D → Prop

variable [AddCommGroup D]

namespace Challenge
variable {s : Term I D} (c : Challenge M s)

/-- Reader covers aim by via. -/
def Solved (r : Reader M D) (x : Context M D) :=
  let f := bipro.lift fun k =>
    r.map (x.sheet * s.sheet M) (x.sheet * c.dest k) ((c.aim k).wl x.sheet.box)
  let g := bipro.matrix fun k j =>
    r.map (x.sheet * c.port j) (x.sheet * c.dest k) ((c.via j k).wl x.sheet.box)
  f.range ≤ g.range

end Challenge

/-- Sequence of trial displacement tags depending only on source tag. -/
abbrev Shifts (I D : Type) :=
  Entry I D → ℕ → Entry I D

/-- Displace to infinitesimal live terms. -/
structure NearZero (e : Edict M D ι) (d : Shifts I D) : Prop where
  displace (t) : e.st.F.supports t.width →
    Tendsto (fun n => Lab.qr (e.head.lab (d t n + t))) atTop (𝓝 0)
  live (t) : e.st.F.supports t.width →
    ∀ᶠ n in atTop, e.head.Live (d t n + t)

/-- All clearing tests succeed after some reserve. -/
def Challenge.Passes {s : Term I D} (c : Challenge M s)
    (e : Edict M D ι) (d : Shifts I D) (a : Crew M D) :=
  ∃ A, Usage e.st.U e.st.K e.st.F e.roles A ∧
    ∀ᶠ n in atTop, ∀ x : Context M D,
      x.OK e.st → x.pre.tag = d s.tag n → x.Use e.st A →
      ∀ r, a r → c.Solved r x

def Crew.Clears (a : Crew M D) (e : Edict M D ι) (d : Shifts I D) :=
  ∀ s (c : Challenge M s), c.Valid e → c.Passes e d a → c.Reversal e

/-- Crew criterion. -/
structure Crew.Ready (a : Crew M D) (e : Edict M D ι) : Prop extends basic : e.Basic where
  rise : e.Rise
  switching : e.Switching
  verified (r) : a r → r.Verified e
  clears : ∃ d, NearZero e d ∧ a.Clears e d

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
