module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.StockEra
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Candidate years in generic cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open CategoryTheory.Langlands
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

/-- Low fields required to bid. In particular, there is a specified system
of incoming cuts: we don't assume it gives all ambient cuts. -/
structure Bullet (B : Backdrop) where
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [meas : Measured C]
  [comp : LengthComplete C]
  [localCore : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [scalar : Subsingleton (Eval C)]
  cast : TFun B.N (FB C)
  sys : WireSys B.N
  showIn : sys.Emb (cast.seq (genT C)).wireSys

attribute [instance] Bullet.abel Bullet.tau Bullet.meas Bullet.comp Bullet.localCore
  Bullet.sem Bullet.tail Bullet.scalar

namespace Bullet

variable (b : Bullet B)

abbrev rep := B.rep.seq b.cast.core

abbrev onto (X : B.N) (p : b.sys.pred X) : Sb (gen b.C (b.cast X)) :=
  b.showIn p

abbrev map {w : Sigils} (p : B.Cuts S b.sys w) : shed_cut S B.rates b.rep w :=
  b.onto _ p

abbrev Lot (l : S.Scope p) (y : ℕ → S.QuakeShape) := Shed l y B.rates b.rep

structure Visible (x : b.Lot l y) : Prop extends x.Sound where
  seen (w : Sigils) (P : x.Pose w.forget.slots) : ∃ p, b.map p = x.rect w P

def rects (x : b.Lot l y) (w : Sigils) (n : ℕ) : Set (shed_cut S B.rates b.rep w) :=
  x.rect w '' {P : x.Pose w.forget.slots | x.Allows w n P}

def ticket (x : b.Lot l y) : Tender.Quote S b.sys := fun w n p =>
  rk (b.map p) ≤ (x.t.sched.harvest w.forget + Query.toll n) * x.t.unit B.gears w ∧
    Ordinary.Pass (b.rects x w n) (Query.toll n * w.mass) (b.map p)

def actual (o : Outpost B) : Bullet B where
  C := o.C
  cast := o.cast
  sys := o.sys
  showIn := .id _

end Bullet

variable (b : I → Bullet B)

abbrev Stock (l : S.Scope p) (y : ℕ → S.QuakeShape) :=
  ∀ i, (b i).Lot l y

abbrev stockBid (A : Badges) (z : I → Badge → ℕ) (S : FieldSetup F) :=
  Bid S (fun i => (b i).sys) (Tender.lot A z)

variable (x : Stock b l y)

abbrev purse : Tender.Purse S (fun i => (b i).sys) := fun i => (b i).ticket (x i)

variable (A : Badges) (z : I → Badge → ℕ)

abbrev cap := Shed.cap B.gears x z A

/-- The limiting volume only depends on schedules. -/
def Volume (U : UFrame I) (r : ℝ) : Prop :=
  Tendsto (fun i => (x i).t.sched.harvest A) U.f (𝓝 r)


/-- A winning candidate realizes the nominal volume and meets every
coupon on every fixed tier up to infinitesimal relative error. -/
structure Meets (U : UFrame I) (r : ℝ) (p : stockBid b A z S) : Prop where
  amount : Tendsto (fun i => rk ((b i).map (p i)) / (cap b x A z).unit i) U.f (𝓝 r)
  auth : Shed.Auth B.gears x z A U r (fun i => (b i).map (p i))

structure Solvent (U : UFrame I) (r : ℝ) : Prop where
  volume : Volume b x A U r
  sky : Shed.Sky B.gears x z A U r

/-- Feasibility input only required on single-slot words! -/
structure Funds (U : UFrame I) (f : Face) : Prop where
  visible (i : I) : (b i).Visible (x i)
  solvent (A : Badges) (z : I → Badge → ℕ) :
    Tender.Rate U f A z → ∃ r, Solvent b x A z U r

/-- Era consequences used above the feasibility layer. -/
structure Paid (U : UFrame I) (f : Face) : Prop extends Funds b x U f where
  pass (A : Badges) (z : I → Badge → ℕ) (r : ℝ) (v : Volume b x A U r)
      (p : stockBid b A z S) :
    Tender.Pass (purse b x) U A z p ↔
      Shed.Auth B.gears x z A U r (fun i => (b i).map (p i))
  ripe : Tender.Ripe (purse b x) U f
  meets (A : Badges) (z : I → Badge → ℕ) (hne : A.Nonempty) (h : Terrain.On U f A z)
      (p : ∀ i, (B.script S (b i).sys).Plan)
      (on : ∀ᶠ i in U.f, (p i).On (A.withZoom (z i)))
      (ok : Agenda.Checks (Tender.agendas (purse b x)) U (Tender.lot A z) p) :
    ∃ r, Volume b x A U r ∧ Meets b x A z U r (fun i => p i _)

class FundsLaw [GenericKit.{0}] : Prop where
  pay {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
      {I : Type} {b : I → Bullet B} {p : Nat.Primes} {l : S.Scope p} {y}
      {x : Stock b l y} {U : UFrame I} {f} :
    Funds b x U f → Paid b x U f

end OAI.NumberTheory.Langlands.LatticeModifications.Place
