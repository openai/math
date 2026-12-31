module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Van
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Ground

/-!
# Peak calendar: the year

The literal era version of one joint peak calendar. We retain geometric and
role choices as parameters: the year (thus its era pricing) is fixed before
choosing costs, masks, roles etc. It provides simultaneously the unary snaps
at both slots, the spire floor, and the raw economics cab at the wheel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open Lander Author

variable {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {T : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D}
  {b : Album x U} {P : Site l y}

/-- One shooting year at the binary site. -/
structure Year (b : Album x U) (P : Site l y) where
  d : Deck U
  m : (σ.theme I).Records
  flap : I → Option Tray
  stay : P.s.Stays P.t.venue

namespace Year

variable (a : Year b P)

abbrev snap : b.Snap where
  y := y
  t := P.t
  d := a.d
  m := a.m
  flap := a.flap

abbrev still : Ministry.Still x U P.t where
  d := a.d
  m := a.m
  W := b.W
  e := b.e
  flap := a.flap

@[instance_reducible]
def van : Van (x := b.run.years) U a.m (b.run.paid a.m).lamp P where
  D := a.d
  c := a.snap.shooting.rates b.H
  W := b.W
  h := a.snap.holder
  lit := b.lit
  sun := a.snap.sun
  b := a.snap.shooting.b
  uni q d := a.snap.shooting.booklet b.H (q.legend y (P.s.slot d))
  raw := a.still.single b.H a.stay
  Z := a.still.both b.H a.stay

abbrev cab := a.van.cab

/-- Local year eligibility, not including role, album-wide or
head-specific hypotheses. -/
structure Current : Prop where
  good : P.Good
  w : 1 ≤ b.W
  clear : ∃ f, a.snap.Clear f ∧ P.F ⊆ f

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
