module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single

/-!
# A template for standalone issuance (toward §101)

For the case of a given geometry and one donor, the `Vintner`
builds most of a stationary header. Specifically leaves recipe,
pad, and choice of rank dress as parameters.
We use `Solo.Donor.single` (same underlying seat as donor,
regulator based on seat schedule).
Choose the rank schedule with precisely the requested displacement;
each station will use a pad. A default pad `stamp` is available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo


variable {Leg : Type} {c : ClockData Leg}

/-- Increase reference by `o`; thus relative color **decreases**. -/
def advanced (s : Schedule c) (o : Leg → ℝ) : Schedule c :=
  { s with reference := fun n => s.reference n + o }

lemma advance_relative (s : Schedule c) (o : Leg → ℝ) (a : Col) :
    s.relative a - (advanced s o).relative a = c.shift o 0 := by
  funext j
  simp only [Schedule.relative, ClockData.shift, advanced, Pi.sub_apply, Pi.zero_apply,
    ClockData.extend_neg, ClockData.extend_add, Pi.neg_apply, Pi.add_apply]
  abel

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

section stamp

variable {I : Type} {U : UFrame I}

/-- Single-card pad: given tempo, name 0, records by Button. -/
def stamp (P : Pulp W) (t : Tempo U) : (P.seat.script.theme I).Pad U where
  pal := P.face
  tempo := t
  name := 0
  data := (P.patch I).button ({⟨t, P.face, 0⟩} : Deck U).tray

/-- Viability and a valid tempo suffice to work at this stop. -/
lemma stamp_apt_at [VelocityKit.{0}] {P : Pulp W} (v : P.Viable)
    {t : Tempo U} (vt : t.Valid) {G : Face} (sub : G ⊆ P.face) :
    (P.patch I).Apt G P.face (stamp P t) := by
  let a : Card U := ⟨t, P.face, 0⟩
  have good := Deck.valid_singleton a vt
  have under : ({a} : Deck U).Under P.face := by
    refine ⟨good, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro x hx
      rewrite [Finset.mem_singleton.mp hx]
      exact v.nonempty
    · intro x hx
      rewrite [Finset.mem_singleton.mp hx]
      exact le_rfl
  have ok := Theme.Patch.ok_button good (v.can under)
  refine ⟨⟨⟨sub, le_rfl⟩, good, ?_, ?_, a, Finset.mem_singleton_self _, rfl⟩, ok⟩
  · intro x hx
    rewrite [Finset.mem_singleton.mp hx]
    exact vt
  · intro x hx
    rewrite [Finset.mem_singleton.mp hx]
    exact ⟨P.face, ⟨sub, le_rfl⟩, le_rfl, rfl⟩

lemma stamp_apt [VelocityKit.{0}] {P : Pulp W} (v : P.Viable)
    {t : Tempo U} (vt : t.Valid) :
    (P.patch I).Apt P.face P.face (stamp P t) :=
  stamp_apt_at v vt le_rfl

end stamp

structure Vintner (W : Palace S) where
  donor : Donor W
  g : Rise donor.l Unit
  site : Vineyard g
  offset : S.Leg → ℝ
  face : Face

namespace Vintner

variable (X : Vintner W)

abbrev Suit := X.donor.Suit

abbrev sched := advanced X.site.t.sched X.offset

variable [VelocityKit.{0}] (d : X.Suit)

/-- Single-donor appointment through this geometry. -/
def pulp : Pulp W :=
  X.donor.single d X.face X.site.t X.sched X.offset

abbrev stay := (X.pulp d).stay

lemma viable (h : X.donor.SelfService) (ne : X.face.Nonempty)
    (fit : Terrain.Fits X.face X.site.t) : (X.pulp d).Viable :=
  h.single d <|
    X.donor.fits_single d _ _ ne fit (fun a _ => advance_relative _ _ a)

variable {I : Type} {U : UFrame I}

abbrev Pad (U : UFrame I) :=
  ((X.pulp d).seat.script.theme I).Pad U

variable (i : X.Pad d U)

abbrev Apt :=
  ((X.pulp d).patch I).Apt X.site.θ.pair.face X.face i

variable [Reamp.{0}] [Serre.Available.{0}]

abbrev Recipe :=
  Cuisine.Recipe U (((X.pulp d).seat.years I).lamp i.data)
    (Anchor.Plaque S)

/-- The header. We'll ask for a recipe giving a real deployment. -/
def station (r : X.Recipe d i) : Station W U where
  P := X.stay d
  g := X.g
  site := X.site
  i := i
  r := r

end Vintner
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
