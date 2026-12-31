module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable

/-!
# The low part of a station specialization

A `Shift` has both solution-level transfer (before considering the
coefficient arena) and emission transfer for comparing scene categories.
Crucially its syntax is entirely local, row by row: in each year
we specify a correspondence against a family of new years.
It is not tied to any tempo, palette, patch, case or geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable [Serre.Available.{0}]

abbrev Years.pull (x : Years K S) (f : J → I) : Years K (S.pull f) := fun j => x (f j)

/-- One year against a family. -/
structure Coil {R : Script} (x : Year K R) (V : UFrame J) (y : Years K T) where
  reel : Script.Reel R T
  day : Coinage x V y

namespace Coil

variable {R : Script} {x : Year K R} {y : Years K T}

instance : Inhabited (Coil x V y) := ⟨⟨⟨fun _ _ _ => False⟩, default⟩⟩

/-- Reel compatible with ties; ability to accept records meeting that relation. -/
structure Stable (k : Coil x V y) : Prop where
  changes : x.Changes V y
  authority : k.day.Authority
  coherent : k.day.Coherent
  works : k.reel.Works V
  accepts (m : R.Record) (n : T.Records) :
    m.Sound → (∀ᶠ j in V.f, (n j).Sound ∧ m.tray = (n j).tray) →
    k.reel.On m.tray.sigils m.plan n.plan → k.day.accepts m n

end Coil

structure Shift (x : Years K S) (b : U.Branch V) (y : Years K T) where
  coil (i) : Coil (x i) (b.over i) y
  deriving Inhabited

namespace Shift

variable {x : Years K S} {b : U.Branch V} {y : Years K T}
variable (k : Shift x b y)

def Stable : Prop := ∀ᶠ i in U.f, (k.coil i).Stable

@[instance_reducible]
def cable : S.Cable T := fun i => (k.coil i).reel

@[instance_reducible]
def calendar : Calendar x b y := ⟨fun i => (k.coil i).day⟩

/-- Alignment condition between two records.
Deck-free variant of `k.cable.Goes` also requiring tray equality. -/
structure Links (m : S.Records) (n : T.Records) : Prop where
  tray : ∀ᶠ j in V.f, (n j).tray = (m (b.base j)).tray
  reel : ∀ᶠ i in U.f, (k.coil i).reel.On (m i).tray.sigils (m i).plan n.plan

variable {k} {m : S.Records} {n : T.Records}

theorem Stable.calendar (h : k.Stable) : k.calendar.Stable where
  changes := h.mono fun _ v => v.changes
  authority := h.mono fun _ v => v.authority
  coherent := h.mono fun _ v => v.coherent

theorem Stable.works (h : k.Stable) : k.cable.Works b :=
  h.mono fun _ v => v.works

theorem Stable.accepts (h : k.Stable) (z : k.Links m n)
    (hm : ∀ᶠ i in U.f, (m i).Sound) (hn : ∀ᶠ j in V.f, (n j).Sound) :
    k.calendar.Match m n where
  tray := z.tray
  accepts := by
    filter_upwards [h,z.reel,hm,b.eventually_iff.mp hn,b.eventually_iff.mp z.tray]
      with i hi zr mi ni ei
    refine hi.accepts (m i) n mi ?_ zr
    filter_upwards [ni,ei,b.back i] with j nj ej bj
    exact ⟨nj,by rw [ej,bj]⟩

theorem links_iff {d : Deck U} {e : Deck V} (s : d.Sync b.base e)
    (hm : ∀ᶠ i in U.f, (m i).tray = d.tray i)
    (hn : ∀ᶠ j in V.f, (n j).tray = e.tray j) :
    k.Links m n ↔ k.cable.Goes d m n := by
  refine ⟨fun z => ?_, fun h => ⟨?_,?_⟩⟩
  · filter_upwards [z.reel,hm] with i zr eq
    rwa [← eq]
  · filter_upwards [hn,b.tendsto.eventually hm] with j ej dj
    rw [ej,dj,s.tray]
  filter_upwards [h,hm] with i hi eq
  rwa [eq]

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
