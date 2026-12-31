module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.BiproWhisker

/-!
# Installing multipliers

Ambient raw arithmetic for Papers 4/5.

Given the ordinary book (indexed by sigils) and heat source on every wire,
build a mill for each assignment of zooms to badges. Coherent on restriction.
We may then wish to pad by another battery for making charts. It suffices
to choose this battery for a **countable** family of columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

abbrev Dust.Zoom := Badge → ℕ

variable {K : Ac.{0}} [Tensor K]

def Book.zoom (b : Book K Sigil) (z : Dust.Zoom) : Book K Badge :=
  b.pull (fun A => Badges.withZoom A z) (Badges.empty_withZoom z)

namespace Dust

section
variable {α : Type} (m : Mill K α) (r : Book K (Finset α))

/-- Add a spectator to grain carriers. -/
def Mill.pad : Mill K α where
  b := m.b
  r :=
    { book := m.r.book.tensor r
      turn := fun H j => RotorSet.pad (m.r.turn H j) (r.v H) }

variable [DecidableEq α]

def Mill.padCol (c : Cell α) : IsoA ((m.cell c).col ⊗ₒ r.v c.G) ((m.pad r).cell c).col :=
  (bipro.wrIso ..).trans (bipro.iso fun _ => tAssoc ..)

def Mill.padRow (c : Cell α) : IsoA ((m.cell c).row ⊗ₒ r.v c.G) ((m.pad r).cell c).row :=
  (bipro.wrIso ..).trans (bipro.iso fun _ => tAssoc ..)

end

/-- Ambient mill source at a family of zooms. Does not yet include the
additional battery for charting the signed solutions. -/
structure Furnace (K : Ac.{0}) [Tensor K] where
  b : Book K Sigil
  source (X : K) : Spigot X

namespace Furnace

variable (L : Furnace K) (z : Zoom)

def torch (j : Badges) :=
  L.source (bip ((L.b.zoom z).v j) ((L.b.zoom z).v j))

def mill : Mill K Badge where
  b := L.b.zoom z
  r := RotorSet.make fun j => (L.torch z j).val

def pads (X : K) : Book K Badges := tensorBook fun _ => X

def padded (X : K) : Mill K Badge := (L.mill z).pad (pads X)

/-- Family of columns that the additional battery should handle. We will
show that this set is countable. -/
def testSet : Set K :=
  {Y | ∃ z B, ∃ c : Cell Badge, c.Fits B ∧ Y = ((L.mill z).cell c).col}

structure Lit (r : K → ℝ) : Prop where
  rank : Spigot.IsRank r
  one : r (tUnit K) = 1
  source : ∀ X, (L.source X).Rotor r

end Furnace

structure Mill.Lit {α : Type} [DecidableEq α] (m : Mill K α)
    (B : Finset α) (r : K → ℝ) : Prop where
  valid : m.Valid B
  heated : m.Heated B
  light : m.Light r B

section

variable {N : Ac.{0}} [Tensor N] {G : TFun K N}
  {m : Mill K Badge} (r : Book K Badges) (c : Cell Badge)

/-- Identify padded columns and rows after change of category. -/
def Mill.padColIso (m : Mill K Badge) (r : Book K Badges) (G : TFun K N) (c : Cell Badge) :
    IsoA (G (m.cell c).col ⊗ₒ G (r.v c.G)) (G ((m.pad r).cell c).col) :=
  (G.mul ..).trans (G.iso (m.padCol r c))

def Mill.padRowIso (m : Mill K Badge) (r : Book K Badges) (G : TFun K N) (c : Cell Badge) :
    IsoA (G (m.cell c).row ⊗ₒ G (r.v c.G)) (G ((m.pad r).cell c).row) :=
  (G.mul ..).trans (G.iso (m.padRow r c))

structure PadLaw (m : Mill K Badge) (r : Book K Badges) : Prop where
  d (c : _) :
    (m.cell c).d ▷ₐ r.v c.G ≫ₐ (m.padRow r c).hom =
      (m.padCol r c).hom ≫ₐ ((m.pad r).cell c).d
  col {N : Ac.{0}} [Tensor N] {G : TFun K N} (g : Chart m G) (h : Chart (m.pad r) G) :
    g.base = h.base → ∀ c,
      (g.col c).proj ▷ₐ G (r.v c.G) ≫ₐ (m.padColIso r G c).hom =
        (m.padColIso r G c).hom ≫ₐ (h.col c).proj
  row {N : Ac.{0}} [Tensor N] {G : TFun K N} (g : Chart m G) (h : Chart (m.pad r) G) :
    g.base = h.base → ∀ c,
      (g.row c).proj ▷ₐ G (r.v c.G) ≫ₐ (m.padRowIso r G c).hom =
        (m.padRowIso r G c).hom ≫ₐ (h.row c).proj

end

structure FurnaceLaw (K : Ac.{0}) [Tensor K] : Prop where
  pad (m : Mill K Badge) (r) : PadLaw m r
  countable (L : Furnace K) : L.testSet.Countable
  same (L : Furnace K) {B : Badges} {z z' : Zoom} :
    (∀ b ∈ B, z b = z' b) → Mill.Agrees B (L.mill z) (L.mill z')
  padded_same (L : Furnace K) {B : Badges} {z z' : Zoom} :
    (∀ b ∈ B, z b = z' b) → ∀ X, Mill.Agrees B (L.padded z X) (L.padded z' X)
  lit (L : Furnace K) {r} : L.Lit r → ∀ B z, L.b.Valid (Badges.withZoom B z) →
    (L.mill z).Lit B r ∧ ∀ X, r X = 1 → (L.padded z X).Lit B r

class FurnaceKit : Prop where
  law {K : Ac.{0}} [Tensor K] : FurnaceLaw K

/-- Open out one battery from a nonempty pad inventory. -/
def Furnace.padIso (X : K) {H : Finset Badges} {j : Badges} (hj : j ∈ H) :
    IsoA (X ⊗ₒ (Furnace.pads X).v (H \ {j})) ((Furnace.pads X).v H) :=
  ((tensorBook.one (fun _ => X) j).tensor (.refl _)).trans <|
    ((tensorBook.strong _ H).mul_iso
      (cat_sdiff (Finset.singleton_subset_iff.mpr hj)) (by simp)).iso

end Dust
end OAI.NumberTheory.Langlands.LatticeModifications

