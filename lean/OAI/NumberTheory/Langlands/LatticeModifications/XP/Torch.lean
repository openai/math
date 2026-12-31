module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pitch

/-!
# A year carrying horizontal fees

Atop years with the ordinary width-only (bare) station setup, on one
horizontal palette only. Add horizontal fees every year on words and
authorize steps at these fees. These are the local data to present horizontal
stations in parallel to the bare stations.

The observing lamps are the same as in bare unless otherwise specified.
For example, at the actual end one can use a wider lamp to also observe at
other prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Filter

variable {K : Ac.{0}} [Tensor K] {S : Script}

/-- One year's horizontal-fee data on an arbitrary lamp. -/
structure Torch (x : Year K S) (p : Lamp x.bench) where
  cut (m : S.Record) (c : ℚ) (k : Bool) (A : Tokens) :
    p.Cut ((x.gear m).v (deg A))
  punch (m : S.Record) (c : ℚ) : ButtonPass (x.gear m)

namespace Torch

variable {x : Year K S} {p : Lamp x.bench} (t : Torch x p)

/-- Bare yaw-zero spark inclusion. -/
def Joins (F : Face) (m : S.Record) (b : x.Buttons) :=
  ∀ A ⊆ m.tray.kit.tokens, A.Fits F → A.Steps → ∀ v, b m A v → t.punch m 0 A v

/-- Alignment for a record enlargement (same lamp). -/
structure Aligns (F : Face) (m n : S.Record) : Prop where
  reissue (c A) : A ⊆ m.tray.kit.tokens → A.Fits F → A.Plain →
    ∀ v, t.punch m c A v → ∃ v', ArrowEq v.val v'.val ∧ t.punch n c A v'
  heq (c k A) : A ⊆ m.tray.kit.tokens → A.Fits F → A.Plain →
    HEq (t.cut m c k A) (t.cut n c k A)

end Torch

variable {I : Type} {T : Theme I}

abbrev Torches (x : Years K T) (p : ∀ i, Lamp (x i).bench) :=
  ∀ i, Torch (x i) (p i)

abbrev Narrow (x : Years K T) := Torches x (fun i => (x i).lamp)

namespace Torches

variable {x : Years K T} {p : ∀ i, Lamp (x i).bench} (t : Torches x p) (U : UFrame I)

@[instance_reducible]
def punch (m : T.Records) : Brand (x.machine m) :=
  fun i => (t i).punch (m i)

@[instance_reducible]
def duo (F : Face) (a : ℚ) (m : T.Records) : Duplex (M := x.machine m) p ℚ where
  zone := Live F a
  cut c k := fun i => (t i).cut (m i) c k

/-- Active horizontal fees. -/
structure LitUp (F : Face) (a : ℚ) (m : T.Records) (d : ℕ) : Prop where
  pos : 0 < a
  unary : ∃ r, F.slots = {r}
  pledge : Pledge (m.station U F) 3 (t.punch m) d a (t.duo F a m)
  stretch : (t.duo F a m).Stretch (m.station U F)

end Torches

end OAI.NumberTheory.Langlands.LatticeModifications.XP
