module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat

/-!
# Box office for a stationary appointment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable (P : Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)


variable {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev role (d : Deck U) (m : (P.seat.script.theme I).Records) :
    Gig.Seat W P.seat.sys U where
  dress := P.seat.dress
  deck := d
  m := m
  f := P.face
  A _ := P.ask
  sched _ := P.sched

abbrev office (U : UFrame I) :
    Gig.Office (fun _ => P.seat.sys) P.out P.l a U U :=
  .booth U P.vol t (fun _ => P.turn)

abbrev booth (b : U.Branch V) :
    Gig.Office (fun _ => P.seat.sys) P.out P.l a U V :=
  (P.office t U).extend b

lemma office_opens (U : UFrame I) : (P.office t U).Opens := Gig.Office.booth_opens ..

lemma booth_opens (b : U.Branch V) : (P.booth t b).Opens :=
  (P.office_opens t U).extend b

lemma booth_branch (b : U.Branch V) : (P.booth t b).b = b := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
