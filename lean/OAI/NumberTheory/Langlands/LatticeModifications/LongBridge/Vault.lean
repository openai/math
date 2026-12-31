module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! The basic wheel's rate pair and reading. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]

abbrev bulbs (p : Lamps B) := fun i => (p i).film

abbrev wheel (U : UFrame I) (p : Lamps B) := haze U (bulbs p)

abbrev WheelDial (U : UFrame I) (p : Lamps B) := Dial (wheel U p)

abbrev till (U : UFrame I) (p : Lamps B) := amber U (bulbs p)

abbrev wire (U : UFrame I) (p : Lamps B) (a : Batch B.N) :=
  (wheel U p).fuse.obj (glow p a)

abbrev wireMap (U : UFrame I) (p : Lamps B) (f : Tape B a b) :
    Mor (wire U p a) (wire U p b) :=
  (wheel U p).fuse.map (f.map p)

/-- High and low cutoff. Convention: `false` high. -/
abbrev Vault (p : Lamps B) := Bool → Plate p

namespace Vault

variable (v w : Vault p)

abbrev claim (a : Batch B.N) (k : Bool) :=
  (v k).claim (Office.forms _ a)

/-- The year ports used for the pixel reading. -/
def ports (a : Batch B.N) : Ports (bulbs p) :=
  fun i => ⟨_, v.claim a false i, v.claim a true i⟩

variable (U : UFrame I)

abbrev cut (a : Batch B.N) (k : Bool) : Sb (wire U p a) :=
  (wheel U p).fuse.cut (v.claim a k)

/-- Reading (base price). -/
abbrev cash (a : Batch B.N) : (till U p).C :=
  pixel U (v.ports a)

/-- Flash map of readings. -/
abbrev map (f : Tape B a b) : Mor (v.cash U a) (w.cash U b) :=
  flash U (v.ports a) (w.ports b) (f.map p)

/-- Paying at both canonical claims. -/
def Earns (f : Tape B a b) : Prop :=
  ∀ k, (wireMap U p f).push (v.cut U a k) ≤ w.cut U b k

end Vault

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
