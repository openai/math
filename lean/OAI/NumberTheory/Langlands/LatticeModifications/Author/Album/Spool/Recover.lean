module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.SpoolFly
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Flight

/-! # Recovery through any actual spool at any admitted paying rig -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap} {p₀ : a.Photo}

variable [Serre.Available.{0}] (r : Spool x U V)

abbrev Pack (p₀ : a.Photo) (z) :=
  ∀ j, (r.years.scenes r.split p₀.g (r.records a) j).Passbook (p₀.counter z).dir

/- The standard pack is `r.pile`. We allow others to
make explicit re-mintings of that passbook. -/

abbrev board (p₀ : a.Photo) (z) (P' : r.Pack p₀ z) (c : Seal.Mode) :=
  r.years.bundle r.split p₀.g (r.records a) (p₀.counter z) P' c

abbrev clipper (g : Face) (a : b.Snap) :=
  r.years.clips r.split g (r.records a)

abbrev Recovered (p₀ : a.Photo) (z) (P' : r.Pack p₀ z) (c) :=
  (r.board p₀ z P' c).Recovered (r.scan p₀.g a c) (p₀.g.light r.grade)
    ((r.clipper p₀.g a).forget p₀.g.plainHead.eff)
    ((r.clipper p₀.g a).lift p₀.g.plainHead.eff)

def Replays (p₀ : a.Photo) (z) (P' : r.Pack p₀ z) :=
  ∀ᶠ j in V.f,
    Recovery.Replay (p₀.counter z) (r.pile p₀ z j) (P' j) (p₀.g.light r.grade)

theorem replays (p₀ : a.Photo) (z) :
    r.Replays p₀ z (r.pile p₀ z) :=
  Eventually.of_forall fun _ => Recovery.replay ..

variable {r} [LocalCore C] [SemTensor C] [TailTensor C]
    [Custodian.Period.TillKit] [Recovery.FlightLaw]

theorem Turning.recovery (h : r.Turning border) (hp : p₀.Admitted border)
    {z} (ok : p₀.stage.book.ok z) {P'} (s : r.Replays p₀ z P') (c : Seal.Mode) :
    r.Recovered p₀ z P' c :=
  Recovery.FlightLaw.recovered (h.aloft hp ok) (h.photo_choir hp) s c

theorem Turning.recovers (h : r.Turning border) (hp : p₀.Admitted border)
    {z} (ok : p₀.stage.book.ok z) (c : Seal.Mode) :
    r.Recovered p₀ z (r.pile p₀ z) c :=
  h.recovery hp ok (r.replays ..) c

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
