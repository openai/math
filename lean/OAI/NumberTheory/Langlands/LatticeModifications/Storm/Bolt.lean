module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Pass

/-!
# Duo passage

Two donors issue exactly the same class of booked recipes at the
pair, nonempty. The issuance itself uses coupled receipts, beyond
earning the card itself or having weather.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {c : Counter W}

section
variable {I : Type} {U : UFrame I}

abbrev Counter.series (c : Counter W) (d : Deck U) (m) :=
  (c.seated d m).series c.pair

variable (r : Rider c a) (t : r.Place)

abbrev Rider.rank (d : Deck U) (m) := (r.stay.pulp t).RankDeck c.pair.face d m

abbrev Rider.meet (U : UFrame I) := (r.stay.office t U).meeting r.tune c.j

abbrev Rider.Booked (d : Deck U) (m z) := r.stay.Booked t r.tune c.j U d m z

omit [VelocityKit] [Reamp] [Serre.Available] in
lemma Rider.change_rank {s : Rider c a} {u : s.Place} {d : Deck U} {m : (c.seat.script.theme I).Records}
    (k : s.rank u d m) : r.rank t d m :=
  ⟨⟨k.ne,k.under,k.covers⟩,k.ok⟩
end

structure Flux (r : Rider c a) (t : r.Place) (s : Rider c a) (u : s.Place) : Prop where
  couples {I : Type} {U : UFrame I} [U.CI] {d : Deck U} {m : (c.seat.script.theme I).Records} :
    r.rank t d m →
    (c.series d m).ReadsTatted (r.meet t U) c.high.Wide ∧
    (c.series d m).ReadsTatted (s.meet u U) c.high.Wide ∧
    (c.series d m).Coupled (r.meet t U) (s.meet u U) c.high.Wide

structure Bolt (r : Rider c a) (t : r.Place) (s : Rider c a) (u : s.Place) : Prop where
  left : Pass r.stay t r.tune c.j
  right : Pass s.stay u s.tune c.j
  flux : Flux r t s u
  booked {I : Type} {U : UFrame I} (d : Deck U) (m z) :
    r.Booked t d m z ↔ s.Booked u d m z

variable {r s : Rider c a} {t : r.Place} {u : s.Place}

omit [Serre.Available] in
lemma Flux.symm (f : Flux r t s u) : Flux s u r t := by
  constructor
  intro I U ci d m k
  obtain ⟨l,r,c⟩ := f.couples (r.change_rank t k)
  exact ⟨r,l,c.symm⟩

lemma Bolt.symm (f : Bolt r t s u) : Bolt s u r t :=
  ⟨f.right,f.left,Flux.symm f.flux,fun d m z => (f.booked d m z).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
