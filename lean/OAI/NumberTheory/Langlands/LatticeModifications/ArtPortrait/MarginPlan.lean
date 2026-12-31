module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Portrait

/-! Portraits at all-vertex bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

section

variable {k : Type} [Field k] {X Y : Space k}

abbrev PrismHue (X : Space k) := EPicR (GD.discrete X)

def tint (f : X ⟶ Y) : PrismHue Y →ₗ[ℝ] PrismHue X :=
  EPicR.pull (GD.fromDiscrete _ f)

/-- Ampleness of a rational Picard class. -/
def Bright (y : PrismHue Y) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ L : ELine (GD.discrete Y),
    Ample L.val ∧ EPicR.cls L = n • y

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

/-- A choice of lattice centers and radii, slot by slot. Use lattices defined over k,
commensurable to the standard lattice (e.g. Frobenius-fixed rational lattices).
The size is a clearing radius. -/
structure Border (R : Roster) where
  width : R.I → ℕ
  center : R.I → (pt R.k ⟶ latSpace R.p R.k R.n R.E)
  offset : R.I → ℕ
  near (i : R.I) (A : R.Alg) : Within (offset i) ((center i).app ())
    (latSpace.std R.p R.n R.E A)
  size : ℕ
  room (i : R.I) : width i + offset i ≤ size

def Border.std (R : Roster) (a : ℕ) : Border R where
  width _ := a
  center _ := latSpace.stdHom ..
  offset _ := 0
  near _ _ := Within.refl ..
  size := a
  room _ := by simp

/-- All vertices within bounds. -/
def Tight [PerfectRing A R.p] (c : Border R) (b : Wall.Badge S A) : Prop :=
  ∀ i t, Within (c.width i) ((b.pole.1 i).val.v t) ((c.center i).app ())

/-- Coverage after remarking. -/
def FramesAll (S : Shape R) (a : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    [PerfectRing (CommAlgCat.of R.k K) R.p] (b : Wall.Badge S (CommAlgCat.of R.k K)),
    ∃ j : R.JAll, Tight (Border.std R a) (j • b)

/-- Proper piece of marked chains within the given border (bound on all vertices).
Typically used at p.a = c.size to impose no other bounds; in general, intersects
with the endpoint bound. -/
structure TightPiece (p : Scene Y D) (c : Border R) (u : Subsp p.Plate) : Prop where
  closed : ClosedImm u.ι
  proper : House u.space
  perfect : IsPerfect R.p u.space
  mem {A : R.Alg} (z : p.Frame A) : u.mem (p.hang.app z) ↔ Tight c z.val.badge

/-- Comparison expressing restriction to a proper piece. -/
def Matches (p : Scene Y D) (x : EPicR p.s.gd) (y : PrismHue p.Plate) : Prop :=
  EPicR.pull (relay p.piece.gd) y = EPicR.pull (p.r.sliceMap p.s p.a p.d) x

/-- Ample after restricting to the all-vertex piece. -/
def TightSunny (p : Scene Y D) (c : Border R) (x : EPicR p.s.gd) : Prop :=
  ∃ u, TightPiece p c u ∧ ∃ y, Matches p x y ∧ Bright (tint u.ι y)

/-- Testing compact ampleness at a label d.
Every selected geometric mark is covered by some border, up to J-shift,
with ampleness on the corresponding proper piece. -/
def Presents (r : Reading D O) (s : Y.gd.Pixel) (x : EPicR s.gd) (d : D.Stone) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    [PerfectRing (CommAlgCat.of R.k K) R.p] (z : RootPt Y (CommAlgCat.of R.k K)),
    d ∈ z.event r → (Y.space.onSet s.set).mem z.pt →
    ∃ (j : R.JAll) (c : Border R), Tight c (j • z.badge) ∧
      TightSunny ⟨r,s,c.size,(MulOpposite.op j)⁻¹ • d⟩ c x

/-- Marquee: can test on all-vertex pieces instead. -/
structure Marquee (Y : Special O) (D : Setting R) : Prop where
  wide : ∀ᶠ a in Filter.atTop, FramesAll S a
  tight (p : Scene Y D) (c : Border R) : ∃! u, TightPiece p c u
  components (p : Scene Y D) (c : Border R) (x : EPicR p.s.gd)
    (rx : RealCoeff.Rational x) (u : Subsp p.Plate) (hu : TightPiece p c u)
    (y : PrismHue p.Plate) (m : Matches p x y)
    (test : ∀ Z ∈ irreducibleComponents u.space.Pt,
      Bright (tint (u.space.red Z).ι (tint u.ι y))) :
    TightSunny p c x
  all {r : Reading D O} {s : Y.gd.Pixel} {x : EPicR s.gd} {d : D.Stone} :
    RealCoeff.Rational x → Presents r s x d → ∀ a, Sunny ⟨r,s,a,d⟩ x
  ample {r : Reading D O} {s : Y.gd.Pixel} {x : EPicR s.gd} :
    RealCoeff.Rational x →
    Dense {d | Presents r s x d} → r.PieceAmple s x

/-- In particular one can test on proper pieces with a fixed
covering radius (all vertices). -/
lemma Presents.fixed {r : Reading D O} {s : Y.gd.Pixel} {x : EPicR s.gd} {a : ℕ}
    (wide : FramesAll S a) (d : D.Stone)
    (h : ∀ j : R.JAll, TightSunny ⟨r,s,a,MulOpposite.op j • d⟩ (Border.std R a) x) :
    Presents r s x d := by
  intro K _ _ _ _ z _ _
  obtain ⟨j,t⟩ := wide K z.badge
  exact ⟨j,_,t,h j⁻¹⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
