module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Potluck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Riff

/-!
# The high-low artifact

* Vertical fees anchored in one model Y. One full offer (cold) plus hot
  offers in reserve.
* The cold offer price can be high; so is recovery depth on its earning locus.
* Every hot offer covered by a single hot meter command **on the entire
  earning locus**, irrespective of hot/cold scale. Lower bill may be clipped
  at zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
open Wall AG Ordnance Filter

variable {V I : Type*} [Fintype V] [LinearOrder I] [OrderTop I] [Fintype I]
  {J : Type*} [LinearOrder J] [Fintype J]
  {R : Roster} {S : Shape R} {A : Ordnance S}
  {X Y : A.Rig} {w : Bean X.Fingers V I} {f : Flare I} {r : Riff X}
  (a : Chef w f J) (k : r.Keys Y) (n : ℕ) (L : V → X.Chord)

def scale (_ : Chef w f J) : Drink I J → ℝ := courses f.D 1

abbrev idx (x : Brew.Hot I J) := x.2.val.idx

def tariff (z : X.Fingers) (b : w.Node) := a.blend fun v => w.x z v (w.F.idx b)

def time (d : Drink I J) (x : Brew.Hot I J) :=
  a.scale d * (f.t (idx x) + 1) * a.u

/-- All prices still in vertical units. -/
structure Receipt (d : Drink I J) (z : X.Fingers) (x : Brew.Hot I J)
    (b : w.Node) (share : ℝ) : Prop where
  near : a.k.P * a.time d x ≤ w.reach z b
  small (v) : w.x z v (w.F.idx b) ≤ w.K * a.time d x
  earn (tax) : (w.F.idx b = idx x → tax = 0) →
    (idx x < w.F.idx b → 3 * a.time d x ≤ tax) →
    share ≤ a.dose x * max 0 (a.tariff z b + tax)
  fair : d = some x → w.F.idx b = idx x ∧ share = a.dose x * a.tariff z b

structure Banquet (p : Album A) (r : Riff X) (U : r.Labels)
    (L : V → X.Chord) (M : Drink I J → X.Chord) (waste : ℝ)
    (e : X.Arrow Y) (P : Potluck Y.farm (Brew.Hot I J)) : Prop where
  valid : P.Valid (e.chime ∘ M) a.credit (a.money * a.cap) (a.money * a.trim)
  receipt {y d} : P.occurs y d → ∀ x, ∃ b, a.Receipt d (e.drop y) x b (P.share y (some x))
  heard : ∃ h, r.Echo p U r.bound h ∧ ∀ y d, P.occurs y d →
    a.scale d * a.u ≤ r.boost * y.eval h
  worth : (p.crop Y).Detailed → w.F.r ≤ (p.crop Y).dim →
    P.Worth (e.chime ∘ M) a.credit (p.crop Y)
      ((p.crop Y).gross (e.chime (a.list L)) - waste)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef