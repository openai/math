module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Raster

/-!
# Gram: literal grain rows read out of the mill

Paper 4, Definition capacity:dust (also used in Paper 5).
For a grain of arity d there are d+1 choices (one `none`, d
`some`). `Gram.Kernel` is exactly the literal kernel problem
for any word of grains. In degree zero each assignment `t` contributes
a copy of the term. In degree one we have added the grain's ordinary
word, and there is one row per assignment on the remaining grains (we
ask it at `t` with that grain's choice `none`). Assignments are written
as total dependent functions; entries outside the cell are ignored.

Target: `Gram.Traced` says the binary mill's signed sections precisely
represent the **literal** strict kernel, with compatibility including
multiplication and the ordinary embedding. The Π projection omitting
choice zero is still just `coord top`, followed by reading channel
projections along all the grains (`Gram.retain`); `covers` confirms
these projections exhibit an actual product. The slots `Notch.X`
and `line` of this syntax are to be checked separately (fresh
multiplier criterion, carrier/ribbon).

We do not require a full complex; only its first two terms.
Fee estimates do not follow the simplex proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust

variable {α : Type} {N : Ac.{0}} [Tensor N]

/-- Literal prescription and channel projection at one grain. -/
structure Notch (m : Mill N α) (j : Finset α) (d : ℕ+) where
  X : N
  line : Option (Fin d) → Mor X (m.b.v j ⊗ₒ X)
  proj : Fin d → Mor (m.car {j}) X

instance (m : Mill N α) (j) (d) : Inhabited (Notch m j d) :=
  ⟨⟨tUnit N, fun _ => 0, fun _ => 0⟩⟩

/-- Literal prescriptions against a binary mill. -/
structure Gram (m : Mill N α) (d : Finset α → ℕ+) where
  notch (j) : Notch m j (d j)

namespace Gram

variable [DecidableEq α] {d : Finset α → ℕ+}

section
variable {m : Mill N α} (g : Gram m d)

/-- Carrier on a grain word: tensor product of singleton carriers. -/
abbrev book := tensorBook (fun j => (g.notch j).X)

abbrev car (H : Finset (Finset α)) := g.book.v H

abbrev one (j) : IsoA (g.notch j).X (g.car {j}) :=
  tensorBook.one (fun j => (g.notch j).X) j

theorem strong (F) : g.book.Strong F := tensorBook.strong ..

abbrev term (A : Finset α) (H) := m.b.v A ⊗ₒ g.car H

/-- Splitting off a grain. -/
def sew {H : Finset (Finset α)} {j} (h : j ∈ H) :
    IsoA ((g.notch j).X ⊗ₒ g.car (H \ {j})) (g.car H) :=
  let c := cat_sdiff (Finset.singleton_subset_iff.mpr h)
  ((tRight _).iso (g.one j)).trans ((g.strong H).mul_iso c Finset.Subset.rfl).iso

/-- The indicated multiplier on this grain, with all other grains
as spectators. -/
def turn (H : Finset (Finset α)) (j) (k : Option (Fin (d j))) :
    Mor (g.car H) (m.b.v j ⊗ₒ g.car H) :=
  if h : j ∈ H then RotorSet.carry (RotorSet.pad ((g.notch j).line k) _) (g.sew h) else 0

/-- One entry of a degree-one row. -/
def emit (c : Cell α) (j) (k : Option (Fin (d j))) :
    Mor (g.term c.A c.G) (g.term (c.A ∪ j) c.G) :=
  m.b.v c.A ◁ₐ g.turn c.G j k ≫ₐ (tAssoc ..).inv ≫ₐ m.b.mul c.A j (c.A ∪ j) ▷ₐ _

/-- Solution of all degree-one rows. -/
abbrev Kernel (c : Cell α) {Z : N} (f : Hue d → Mor Z (g.term c.A c.G)) : Prop :=
  Raster.Kernel (g.emit c) c.G f

def mul (a b c : Cell α) :
    Mor (g.term a.A a.G ⊗ₒ g.term b.A b.G) (g.term c.A c.G) :=
  (tInterchange ..).hom ≫ₐ m.b.mul a.A b.A c.A ⊗ₐ g.book.mul a.G b.G c.G

def projOne (j) (k : Fin (d j)) : Mor (m.car {j}) (g.car {j}) :=
  (g.notch j).proj k ≫ₐ (g.one j).hom

/-- Channel projections. -/
def proj (H) (x : Dot d) : Mor (m.car H) (g.car H) :=
  Spatter.map m.r.book g.book (fun j => g.projOne j (x j)) H

def focus (A H) (x : Dot d) : Mor (m.term A H) (g.term A H) :=
  m.b.v A ◁ₐ g.proj H x

variable {B : Finset α} (v : m.Valid B)
include v

theorem proj_unit (x) : m.r.book.unit ≫ₐ g.proj ∅ x = g.book.unit :=
  Spatter.unit _ v.rotor.strong

theorem proj_single (x : Dot d) {j} (h : j ∈ B.powerset) :
    g.proj {j} x = g.projOne j (x j) :=
  Spatter.single _ v.rotor.strong (g.strong _).toValid h

theorem proj_mul (x) {I J H} (c : CatWords I J H) (h : H ⊆ B.powerset) :
    m.r.book.mul I J H ≫ₐ g.proj H x = g.proj I x ⊗ₐ g.proj J x ≫ₐ g.book.mul I J H :=
  Spatter.mul _ v.rotor.strong (g.strong _).toValid c h

end

variable {w : Weave N α} (g : Gram w.toMill d)

/-- Literal coefficient of a signed section, including sign to
make row formulas all plus. -/
def coeff (c : Cell α) : Hue d → Mor (w.v c) (g.term c.A c.G) :=
  Raster.frost (fun b x => w.coord c b ≫ₐ g.focus c.A c.G x)

theorem retain (c : Cell α) (x : Dot d) :
    g.coeff c (fun j => some (x j)) = w.coord c (Bits.top c.G) ≫ₐ g.focus c.A c.G x :=
  Raster.frost_top _ _

/-- Authentication condition. -/
structure Traced (B : Finset α) : Prop where
  covers {H} : H ⊆ B.powerset → Covers H (g.proj H)
  solve {c : Cell α} : c.Fits B → ∀ {Z} (f : Mor Z (w.v c)),
    g.Kernel c (fun t => f ≫ₐ g.coeff c t)
  factor {c : Cell α} : c.Fits B → ∀ {Z} (v : Hue d → Mor Z (g.term c.A c.G)),
    g.Kernel c v → ∃! f, ∀ t, f ≫ₐ g.coeff c t = v t
  product {a b c : Cell α} : Join a b c → c.Fits B → ∀ t,
    w.mult a b c ≫ₐ g.coeff c t = g.coeff a t ⊗ₐ g.coeff b t ≫ₐ g.mul a b c
  base {A} : A ⊆ B → ∀ t, w.ordinary A ≫ₐ g.coeff ⟨A, ∅⟩ t =
    (tRUnit (w.b.v A)).inv ≫ₐ w.b.v A ◁ₐ g.book.unit

end Gram

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
