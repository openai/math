module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Slug

/-!
# Hangar API

Enter a lobby and advance across an arc. Arbitrary good mints at par.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open _root_.CategoryTheory DG Lab PIT Wall

variable {I D σ : Type} [AddCommGroup D] [Finite σ] {R : Roster} {S : Wall.Shape R}
  {P : Counter S σ} {M : Machine I}
  {I' D' σ' : Type} [AddCommGroup D'] [Finite σ'] {R' : Roster} {S' : Wall.Shape R'}
  {Q : Counter S' σ'} {M' : Machine I'}

variable (b : Berth M D P) (c : Berth M' D' Q)

/-- Equipped at a lobby. (In practice we'll vary the plank freely.) -/
structure Apron (L : Lab P.ι) (n : ℕ) : Prop where
  on : b.On n
  paid : b.Paid
  polished : b.B.Polished L n
  tube : L.tube ⊆ P.cone.tube

abbrev lobby (L : Lab P.ι) := b.B.scene L

structure Coin where
  mint : Mint b.B.reader.heart
  good : mint.Good 1
  feasible : b.B.test.Feasible mint.metal.C

/-- Arc across paying desks, routing even the board prices (used to enter as a pilot). -/
structure Flight (L : Lab P.ι) (K : Lab Q.ι) (f : P.dir.desk.Hom Q.dir.desk)
    (g : b.B.seeds.Map c.B.seeds) (r : ℝ) : Prop where
  zero : f.route 0 = 0
  safe : f.route.Safe P.cone Q.cone
  apron : f.route.Safe L K
  gangway : b.Gangway c f g
  link : Nonempty (TillLink b.B c.B g L f.route r)

variable {b c}

abbrev Coin.till (x : b.Coin) := b.tillOver x.mint x.feasible
abbrev Coin.seed (x : b.Coin) := b.B.studio.shadow x.mint

open scoped NNRat

structure Flights (b : Berth M D P) (L : Lab P.ι) (n : ℕ) : Prop where
  ready : (b.lobby L).Ready
  staffed (m) : ((b.lobby L).sec m).Staffed
  feasible {Y : Mint b.B.reader.heart} : Y.Good 1 → b.B.test.Feasible Y.metal.C
  equipped (x : b.Coin) :
    @Till.Equipped _ _ _ x.till (inferInstanceAs (Module ℚ≥0 P.E)) n
  valid (x : b.Coin) : x.till.Valid n
  flies {I' D' σ' : Type} [AddCommGroup D'] [Finite σ'] {R' : Roster} {S' : Wall.Shape R'}
    {Q : Counter S' σ'} {M' : Machine I'} {c : Berth M' D' Q} {K k} (v : c.Apron K k)
    {f g r} (a : b.Flight c L K f g r) (y : c.Coin) :
    (∀ m, y.till.Manifest (b.lobby L) m f.route (y.seed.pre g) r) ∧
    ∀ (x : b.Coin), x.till.Bridge y.till L f x.seed (y.seed.pre g) r

class HangarLaw : Prop where
  flights {I D σ : Type} [AddCommGroup D] [Finite σ] {R : Roster} {S : Wall.Shape R}
    {P : Counter S σ} {M : Machine I} {b : Berth M D P} {L n} :
    b.Apron L n → b.Flights L n

namespace Coin

variable {τ : Type} {N : Lab τ}

abbrev log (x : b.Coin) {A : Scene N} (p : Route τ P.ι) (i : A.seed.Map b.B.seeds) :=
  x.till.cabinBook A p (x.seed.pre i)

/-- A pilot can fly onward. -/
structure Aboard (x : b.Coin) (L : Lab P.ι) {A : Scene N} (m : Seal.Mode) (p : Route τ P.ι)
    (i : A.seed.Map b.B.seeds) (s : ℝ) : Prop where
  safe : p.Safe N L
  manifest : x.till.Manifest A m p (x.seed.pre i) s

end Coin

variable [HangarLaw] {L : Lab P.ι} {n : ℕ} (u : b.Apron L n)

include u

theorem Apron.flights : b.Flights L n := HangarLaw.flights u

variable {τ : Type} {N : Lab τ} {A : Scene N} {m : Seal.Mode}
  {p : Route τ P.ι} {i : A.seed.Map b.B.seeds} {s : ℝ} {x : b.Coin}

theorem Coin.Aboard.valid (h : x.Aboard L m p i s) :
    (x.log p i).Valid m n :=
  h.manifest.valid (u.flights.valid x)

namespace Flight

variable {K : Lab Q.ι} {k} (v : c.Apron K k) {f : P.dir.desk.Hom Q.dir.desk}
  {g : b.B.seeds.Map c.B.seeds} {r} (a : b.Flight c L K f g r) (y : c.Coin)

include v a

theorem enter (m : Seal.Mode) : y.Aboard K (A := b.lobby L) m f.route g r :=
  ⟨a.apron, (u.flights.flies v a y).1 m⟩

variable [BookLaw] [Price.InitialAPI] [SealLaw] (h : x.Aboard L m p i s)

include h

theorem cruise : y.Aboard K (A := A) m (f.route.comp p) (i.comp g) (s*r) where
  safe := a.apron.comp h.safe
  manifest := (((u.flights.flies v a y).2 x).pre i).roll
    (u.flights.valid x) (v.flights.valid y) h.safe h.manifest

theorem issue {j : P.dir.desk.Script} (e : (P.dir.cabin N p).Eligible j) :
    (y.log (A := A) (f.route.comp p) (i.comp g)).issue m (f.script j) =
      (x.log p i).issue m j :=
  (((u.flights.flies v a y).2 x).pre i).issue
    (u.flights.valid x) (v.flights.valid y) h.safe h.manifest e

end Flight

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
