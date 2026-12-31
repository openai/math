module

import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope.Static

/-!
# Album

Core API between studio construction, positive grids, static,
and pairing.

* An album records all the observations that may be needed at a
scene, with a static naked wire reading on the empty seed.
May also be used through a matinee without any good-price hypothesis.
* A band picks a positive grid at some price. The arrows have to be
passive on the static naked readings.
* Roles: coefficient action and world action compatible on these
observations.
* Open: hypotheses allowing assembly of the full hall, including
atoms outside a particular band.
* Shared: hypotheses for a family of albums with a common active
coefficient system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

universe u

variable {S E : Ac.{0}}

/-- A static album (no action yet). -/
structure Album (F : AF S E) (C : TriCat.{0}) (I : Type u) where
  seed : C.ac
  view : I → AF C.ac E
  wire : I → S
  read (i : I) : IsoA (F (wire i)) (view i seed)

namespace Album

variable {F : AF S E} {C : TriCat.{0}} {I : Type u} (v : Album F C I)
  {ι : Type} {dims : ι → ℕ}

/-- Gridband. -/
structure Band (p : Panel dims) where
  tile : p.Point → I
  edge (t : p.Test) (k : ℕ) (j : t.Layer (k+1)) (i : t.Layer k) :
    AT (v.view (tile (t.pt i))) (v.view (tile (t.pt j)))
  printArrow (t : p.Test) (k : ℕ) (j : t.Layer (k+1)) (i : t.Layer k) :
    Mor (v.wire (tile (t.pt i))) (v.wire (tile (t.pt j)))

namespace Band
variable {v} {p : Panel dims} (a : v.Band p)

abbrev raster : Raster p C E := ⟨v.view ∘ a.tile, a.edge⟩

def Matches : Prop :=
  ∀ t k j i, (v.read _).hom ≫ₐ (a.edge t k j i).app v.seed =
    F.map (a.printArrow t k j i) ≫ₐ (v.read _).hom

structure Fits [Finite ι] [Abel E] [Measured E] (b : Budget) (P : Price C) : Prop where
  matchesWire : a.Matches
  projects : (a.raster.screen b).Projects P

end Band

variable [Tensor S] {y : ActionA E S}

structure Roles (y : ActionA E S) where
  x : ActionA C.ac S
  compatible (i) : x.ModData y (v.view i)

variable {v} (w : v.Roles y)

def Roles.reading (i : I) : Periscope F w.x y v.seed :=
  ⟨v.view i, v.wire i, v.read i, w.compatible i⟩

variable {A : Active F} {T : Store.{0}}

/-- Hypotheses for one album. -/
structure Open (z : (regular S).ModData y F) (d : Stored T A) (r : T.Region) : Prop where
  pos (i a) : Above (v.view i) 0 (C.unpack (w.x v.seed a)) ∧
    Below (v.view i) 0 (C.unpack (w.x v.seed a))
  static : Periscope.Static w.reading z d r
  detects : Periscope.Detects w.reading

variable [Abel S] [Measured S] [Abel E] [Measured E]

/-- Shared hypotheses. -/
structure Shared (d : Stored T A) (r : T.Region) : Prop where
  scale : F.Scales 1
  bank : T.Bank r
  gen : Generates (F (tUnit S))
  peel : Stage.Peels d r

/-- Bundle these qualifications for a given album. -/
structure SetUp (v : Album F C I) (z : (regular S).ModData y F) (d : Stored T A) (r : T.Region)
    extends v.Roles y where
  shared : Shared d r
  ok : Open toRoles z d r

namespace SetUp

variable {d : Stored T A} {r : T.Region} {z : (regular S).ModData y F}
  (s : v.SetUp z d r)

def stage : Stage d r C I :=
  Periscope.stage s.ok.static s.ok.detects

abbrev hall : Hall S := s.stage.hall s.shared.peel

theorem adapted : s.hall.Adapted := s.stage.adapted _ s.shared.scale s.ok.pos

variable {p : Panel dims} (a : v.Band p)

abbrev mosaic : Mosaic s.hall p :=
  ⟨a.tile, a.edge, a.printArrow⟩

abbrev booth [Finite ι] (b : Budget) (P : Price C) : Booth s.hall.batch :=
  (s.mosaic a).booth b P

end SetUp

variable {p : Panel dims} [Finite ι] {a : v.Band p} {b : Budget} {P : Price C}

omit [Abel S] [Measured S] in
/-- Detection via a band. -/
theorem Band.Fits.detects (fit : a.Fits b P)
    (pos : ∀ i u, Above (v.view i) 0 (C.unpack (w.x v.seed u)) ∧
      Below (v.view i) 0 (C.unpack (w.x v.seed u))) :
    Periscope.Detects w.reading := by
  have m (u) : a.raster.Pos (w.x v.seed u) := by
    exact fun i => pos (a.tile i) u
  intro u t f g h
  apply fit.projects.good.hom_ext ((a.raster.pos b _).mpr (m u)) ((a.raster.pos b _).mpr (m t))
  intro i
  change bipro.map _ = bipro.map _
  exact congrArg bipro.map (funext fun _ => h _)

namespace SetUp

variable {d : Stored T A} {r : T.Region} {z : (regular S).ModData y F}
  (s : v.SetUp z d r)

def chair : IsoA s.stage.seed v.seed :=
  Periscope.atSeed s.ok.static s.ok.detects

lemma chair_eq (i) :
    (s.stage.first i).hom ≫ₐ (v.view i).map s.chair.hom = (v.read i).hom :=
  Periscope.atSeed_first s.ok.static s.ok.detects i

lemma edge {i j : I} (f : Mor (v.wire i) (v.wire j)) (t : AT (v.view i) (v.view j))
    (h : (v.read i).hom ≫ₐ t.app v.seed = F.map f ≫ₐ (v.read j).hom) :
    Bus.Edge (s.hall.bus i) (s.hall.bus j) f t := by
  apply s.stage.edge _ s.shared.bank s.shared.gen
  apply ((v.view j).iso s.chair).hom_isIso.cancel_right.mp
  erw [Mor.seq_assoc, AF.iso_hom, ← t.natural,
    ← Mor.seq_assoc, s.chair_eq, Mor.seq_assoc (F.map f), s.chair_eq]
  exact h

omit [Finite ι] in
lemma passes (ha : a.Matches) : (s.mosaic a).Passes :=
  fun t k j i => s.edge _ _ (ha t k j i)

theorem good (fit : a.Fits b P) : (s.booth a b P).Good :=
  (s.mosaic a).good b P s.adapted (s.passes fit.matchesWire) fit.projects

end SetUp

variable {d : Stored T A} {r : T.Region} {z : (regular S).ModData y F}

/-- Sufficient coverage criterion. -/
def Rooms (v : Album F C I) (p : Panel dims) (b : Budget) : Prop :=
  ∀ l : Finset I, ∃ P : Price C, ∀ i ∈ l,
    ∃ k : v.Band p, k.Fits b P ∧ ∃ n, Nonempty (AI (v.view i) (v.view (k.tile n)))

omit [Tensor S] [Abel S] [Measured S] in
lemma rooms_at {J : Type*} {φ : Filter J} [φ.NeBot] (P : J → Price C)
    (h : ∀ i, ∀ᶠ j in φ, ∃ k : v.Band p, k.Fits b (P j) ∧
      ∃ n, Nonempty (AI (v.view i) (v.view (k.tile n)))) :
    v.Rooms p b := by
  intro l
  obtain ⟨j,hj⟩ := ((Filter.eventually_all_finset l).mpr (fun i _ => h i)).exists
  exact ⟨P j, hj⟩

theorem SetUp.covers (s : v.SetUp z d r) (rooms : v.Rooms p b) :
    s.hall.batch.Covers := by
  apply Hall.covers
  intro l
  obtain ⟨P,h⟩ := rooms l
  refine ⟨P,fun i hi => ?_⟩
  obtain ⟨k,hk,n,⟨e⟩⟩ := h i hi
  exact Mosaic.split n (s.good hk) e

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
