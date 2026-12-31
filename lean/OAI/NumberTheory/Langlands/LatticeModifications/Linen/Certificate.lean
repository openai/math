module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.AG.QC.HomObj
public import OAI.NumberTheory.Langlands.AG.Orientation
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Which normal polynomial?

Low surface for an auxiliary check at Pair M.
All coefficients at one prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory

variable {n : ℕ} {E : Type}

section
variable {k : Type} [CommRing k] {w : List (Step n E)} {a : Mosaic w} {C : Space k}

abbrev seat (f : C ⟶ a.velvet k) (b : a.Block) :=
  f ≫ a.toPatch k b ≫ (b.val.patchIso k).hom

/-- The i-th associated graded on the given flag. -/
def grade (f : C ⟶ a.velvet k) (b : a.Block) (i : b.val.Edge) : Bund C :=
  (Bund.pull (seat f b)).obj ⟨FlagB.Gr _ _ i, (FlagB.hasRank_Gr ..).isBundle⟩

end

section
variable {k : Type} [CommRing k] {P : Profile n E} {a : Mosaic P.word}
  (z : P.Marker a k) {ι : Type} (idx : P.Panel ≃ ι)

abbrev pin := z.ι ≫ P.castDress a k
abbrev yoke (i) := (P.castLine a k i).pull z.ι

structure Staple : Prop where
  closed : ClosedImm (pin z)
  span (i) : Rialto.PicGenerated (yoke z ∘ Sum.inr) (yoke z i).cls

abbrev flags := z.ι ≫ P.castVelvet a k

def Stamp {τ : Type} (u : τ → P.Panel) : Prop :=
  ∃ (f : z.C ⟶ z.C) (g : P.trimDress k ⟶ P.trimDress k),
    f ≫ flags z = flags z ∧
    f ≫ pin z = pin z ≫ g ∧
    (∀ {A} (x : P.trimDress k A),
      (∃ c, (pin z).app c = g.app x) → (∃ c, (pin z).app c = x)) ∧
    ∀ i, Rialto.PicGenerated (yoke z ∘ u) (Pic.pull f (yoke z i).cls)

def Tiny {τ : Type} (v : τ → ι) (q : Regalia ι) : Prop :=
  ∃ q' : Regalia τ, q.poly = MvPolynomial.rename (Option.map v) q'.poly

/-- Uses only auxiliary hyperplanes (and the final argument). -/
def Pure (B : Regalia ι) : Prop :=
  Tiny (idx ∘ Sum.inr) B

end

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
open PowerSeries

section
variable {C : Space k} {w : List (Step n E)} {a : Mosaic w}

/-- Total Chern power series c₀+c₁X+… -/
def ch (M : QC C) : PowerSeries (A C) := PowerSeries.mk (chern M)

/-- Panel portion. Product over blocks, i,j all distinct ordered. -/
def pinwheel (f : C ⟶ a.velvet k) : PowerSeries (A C) :=
  ∏ b, ∏ i, ∏ j ∈ Finset.Ioi i,
    ch (QC.homObj (grade f b i) (grade f b j).obj) *
    ch (QC.homObj (grade f b j) (grade f b i).obj)

end

variable {P : Profile n E} {a : Mosaic P.word}
  (z : P.Marker a k) {ι : Type} (idx : P.Panel ≃ ι)

def width (j : ι) : A z.C := c1 ((P.castLine a k (idx.symm j)).pull z.ι)

def shuttle (B : Regalia ι) := B.normal (fun j => C (width z idx j) * X) (-1)

structure PinSeal where
  Q : QC (P.trimDress k)
  e : Q ⟶ QC.unit _
  cuts : Bev.Cuts (pin z) e
  r : ℕ
  expected : r + 2 * a.dim = z.m
  rank : ((QC.pull (pin z)).obj Q).HasRank r

variable {z} in
def PinSeal.normal (s : PinSeal z) : QC z.C := QC.dual ⟨_, s.rank.isBundle⟩

/-- Agreement of all coefficients, at an actual BS marker after restriction
to the marked center. Indeed for a homogeneous polynomial, the coefficient
of (-Z)^{m-d} is precisely what is extracted by taking Z = -1, scaling the
width variables by X and reading the coeff of X^d.

Applicable to Markers with pin a closed immersion (BS); others not intended
in MS definition of the normal polynomial.
-/
def Certificate (B : Regalia ι) : Prop :=
  ClosedImm (pin z) →
  Nonempty (PinSeal z) ∧ ∀ s : PinSeal z,
    shuttle z idx B = ch s.normal * pinwheel (flags z)

/-- Polynomial valid on this marked recipe. -/
def Fits (B : Regalia ι) : Prop :=
  B.Homog z.m ∧ B.Monic z.m ∧ Certificate z idx B

/-- Exhibit useful for certifying or replacing B. `y` should be the `highC` parameter,
included for definitionally matching the conclusion of `Exhibit.train`. -/
structure Exhibit (B : Regalia ι) (y : ι → A z.C) : Prop where
  fits : Fits z idx B
  train (cl : ClosedImm (pin z)) (B') (fits' : Fits z idx B') :
    B.normal (Polynomial.C ∘ y) Polynomial.X = B'.normal (Polynomial.C ∘ y) Polynomial.X
  pure_exists (h : Staple z) : ∃ B', Fits z idx B' ∧ Pure idx B'

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
