module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Setoid.Basic
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Pages on a finite alphabet

The alphabet `Ω` is used with `Finite Ω` and `Nonempty Ω`.
See *constituents*, subsection J.2 in Paper 7; also the definitions appearing throughout
e.g. *graded-flags* and *generic-divisibility*. This module concerns pages with arbitrary
digit sizes, with weights the natural logarithms. Thus for example a convention using just
digits of size `q`, weighting by 1, corresponds to scaling the metric by `1/√(log q)`.

* `Partn`, partitions (finer = greater); `Reading`, balanced partitions
* `Page`, product encoding of an alphabet; `Page.point` at given scores
* `BookPoint`, a system of threshold partitions arising from a point on a page
  (i.e. the quotient gluing points of all pages)
* `Book`, a realization of these glued pages in a cone

See also `PagesBasic.lean`, `Book/Book.lean`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Partition of an alphabet. Organized coarsest (`⊥`) to finest (`⊤`). -/
def Partn (Ω : Type) := (Setoid Ω)ᵒᵈ

variable {Ω Ω' ι : Type}

instance : CompleteLattice (Partn Ω) := inferInstanceAs (CompleteLattice (Setoid Ω)ᵒᵈ)

namespace Partn

def setoid (p : Partn Ω) : Setoid Ω := p

/-- In the same cell. -/
def same (p : Partn Ω) : Ω → Ω → Prop := p.setoid.r

abbrev Label (p : Partn Ω) := Quotient p.setoid

def label (p : Partn Ω) (x : Ω) : p.Label := Quotient.mk _ x

def fiber (p : Partn Ω) (i : p.Label) : Set Ω := {x | p.label x = i}

def cell (p : Partn Ω) (x : Ω) : Set Ω := {y | p.same x y}

def count (p : Partn Ω) : ℕ := Nat.card p.Label

/-- Logarithm of number of cells. -/
def mass (p : Partn Ω) : ℝ := Real.log p.count

/-- Partition given by equality of values. -/
def ofFun {α : Type*} (f : Ω → α) : Partn Ω := Setoid.ker f

def comap (p : Partn Ω') (f : Ω → Ω') : Partn Ω := p.setoid.comap f

/-- Size of each cell if all equal. -/
def size (p : Partn Ω) : ℕ := Nat.card Ω / p.count

def Balanced (p : Partn Ω) : Prop := ∀ x y, (p.cell x).ncard = (p.cell y).ncard

end Partn

/-- Balanced partition. -/
@[ext] structure Reading (Ω : Type) where
  part : Partn Ω
  balanced : part.Balanced

instance : PartialOrder (Reading Ω) := PartialOrder.lift Reading.part (fun _ _ => Reading.ext)

/-- Product encoding; use with `Fintype ι`. -/
structure Page (Ω ι : Type) where
  Letter : ι → Type
  enc : Ω ≃ ∀ i, Letter i

def Page.weight (p : Page Ω ι) (i : ι) : ℝ := Real.log (Nat.card (p.Letter i))

def Page.dot [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) : ℝ :=
  ∑ i, p.weight i * x i * y i

/-- Partition revealing the digits in `s`. -/
def Page.part (p : Page Ω ι) (s : Set ι) : Partn Ω :=
  Partn.ofFun (fun a (i : s) => p.enc a i.val)

/-- Thresholds of a point on some page. -/
@[ext] structure BookPoint (Ω : Type) where
  cut : ℝ → Partn Ω
  realizable : ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (x : ι → ℝ),
    cut = fun t => p.part {i | t ≤ x i}

/-- Point with given scores; points are glued across pages iff their cuts are equal. -/
def Page.point [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) : BookPoint Ω where
  cut t := p.part {i | t ≤ x i}
  realizable := ⟨_, ‹_›, p, x, rfl⟩

theorem BookPoint.exists_page (z : BookPoint Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (x : ι → ℝ), z = p.point x := by
  obtain ⟨ι, h, p, x, hcut⟩ := z.realizable
  exact ⟨ι, h, p, x, BookPoint.ext hcut⟩

/-- Squared norm, i.e., page scalar product with self. -/
def BookPoint.energy (z : BookPoint Ω) : ℝ :=
  Classical.epsilon (fun e => ∀ (ι : Type) [Fintype ι] (p : Page Ω ι) x,
    z = p.point x → e = p.dot x x)

/-- Realization of the glued pages in a cone at common nonnegative rate.
On any particular page we have the Euclidean geometry of a flat. -/
structure Book (Ω : Type) (X : Type*) [Dist X] [Zero X] where
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  toFun : BookPoint Ω → X
  pairing_point' {ι : Type} [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) :
    pairing (toFun (p.point x)) (toFun (p.point y)) = rate * p.dot x y

variable {X : Type*} [Dist X] [Zero X]
instance : CoeFun (Book Ω X) (fun _ => BookPoint Ω → X) := ⟨Book.toFun⟩

theorem Book.pairing_point (B : Book Ω X) [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) :
    pairing (B (p.point x)) (B (p.point y)) = B.rate * p.dot x y :=
  B.pairing_point' ..

section comap

/-- Precompose with a relabeling of words. -/
def Page.comap (p : Page Ω ι) (e : Ω' ≃ Ω) : Page Ω' ι :=
  ⟨p.Letter, e.trans p.enc⟩

/-- Precompose with a relabeling of words. -/
def BookPoint.comap (z : BookPoint Ω) (e : Ω' ≃ Ω) : BookPoint Ω' where
  cut t := (z.cut t).comap e
  realizable := by
    obtain ⟨ι, inst, p, x, rfl⟩ := z.exists_page
    exact ⟨_, inst, p.comap e, x, rfl⟩

theorem Page.point_comap [Fintype ι] (p : Page Ω ι) (e : Ω' ≃ Ω) (x : ι → ℝ) :
    (p.comap e).point x = (p.point x).comap e :=
  rfl

end comap

end OAI.NumberTheory.Langlands
