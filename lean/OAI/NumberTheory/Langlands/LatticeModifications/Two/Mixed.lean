module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Flags
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Target: mixed degrees

Fix coordinates over the finite field (as in `Flags`). Use Euler finite
differences as the definition of top intersection numbers. Express
the difference formula over the same scalars as the numerical intersections
(real). Target proof in closure for any algebraically closed field.
-/

@[expose] public section
noncomputable section
open CategoryTheory Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space Euler

variable (k : Type) [Field k] (q n i u : ℕ) [Power k q]

def dminus : ℝ :=
  deg (Minus k q n i) (c Am ^ u * c Bm ^ (n-1-u))

/-- Used for positive i. -/
def dplus : ℝ :=
  deg (Plus k q n (i-1+1)) (c Ap ^ u * c Bp ^ (n-1-u))

structure Model {k : Type} [Field k] (X : Space k) (m : ℕ) : Prop where
  smooth : Smooth (toPt X)
  projective : ProjMap (toPt X)
  pure : PureDim X m
  dim : AG.dim X = m

structure Rotation : Prop where
  finite : FiniteMap (rotate (k := k) (q := q) (n := n) (i := i))
  rank : ((QC.push rotate).obj (QC.unit (Minus k q n i))).HasRank (q^i)
  pullA : Pic.pull rotate Ap = q • (Am : Pic (Minus k q n i))
  pullB : Pic.pull rotate Bp = (Bm : Pic (Minus k q n i))

open Polynomial in
def factors (q : ℕ) (s : Finset ℕ) : ℝ[X] :=
  ∏ j ∈ s, (1 - (q : ℝ[X]) ^ j * X)

/-- Mixed degrees in rank n (n ≥ 2 in the text). -/
structure Mixed : Prop where
  finite (i : ℕ) : Finite (Rational k q n i)
  minus {i : ℕ} (hi : i < n) : Model (Minus k q n i) (n - 1)
  plus {i : ℕ} (hi : 0 < i) (hi' : i ≤ n) : Model (Plus k q n i) (n - 1)
  rotation {i : ℕ} (hi : i < n) : Rotation k q n i
  difference {i u : ℕ} (hi : 0 < i) (hi' : i < n) (hu : u < n) :
    dplus k q n i u - dminus k q n i u = (-1) ^ (i-1) * (N k q n i : ℝ)
  coefficient {i u : ℕ} (hi : i < n) (hu : u < n) :
    (q : ℝ) ^ (i.choose 2) * dminus k q n i u =
      (factors q ((range n).erase u)).coeff i

end OAI.NumberTheory.Langlands.LatticeModifications.Two


end
end

/-!
# Localized change certificate

We compare on the space of triples, graph of the identification off
return. On that graph replace factors one by one using the two comparison
maps. Each change localizes to a sum of degrees on the exceptional
pieces over the individual fixed subspaces.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    [Power k q] {X Y : Space k}

/-- Bi-flags. -/
def graph (k : Type) [Field k] (q n i : ℕ) [Power k q] :
    Subsp (Minus k q n i ×ₛ Plane k n (i-1)) :=
  (plus k q n i).preimage (prod.lift (prod.fst ≫ um) prod.snd)

variable (k q n i) in
abbrev Graph := (graph k q n i).space

def gm : Graph k q n i ⟶ Minus k q n i :=
  (graph k q n i).ι ≫ prod.fst

def gp : Graph k q n i ⟶ Plus k q n i :=
  (plus k q n i).lift (prod.lift (gm ≫ um) ((graph k q n i).ι ≫ prod.snd))
    (fun x => x.property)

def gu : Graph k q n i ⟶ Plane k n i := gm ≫ um

variable (q) in
def fixed (a : X ⟶ Plane k n i) : Subsp X where
  mem x := (F q).app (a.app x) = a.app x
  map φ _ h := by rw [a.naturality,(F q).naturality,h]

variable (q) in
def fixedPts (a : X ⟶ Plane k n i) : Set X.Pt :=
  Set.range (ptMap (fixed q a).ι)




def piece (a : X ⟶ Plane k n i) (r : Rational k q n i) : Subsp X where
  mem {A} x := a.app x = (Plane k n i).map (fromBase A) r.val
  map φ _ h := by rw [a.naturality,h,← Space.map_comp]; simp

namespace Change
open Euler

def L (x : Letter) : QC.Line (Graph k q n (i+1)) := (left x).pull gm

def R' (x : Letter) : QC.Line (Graph k q n (i+1)) := (right x).pull gp

def compare (x : Letter) :
    (L x : QC.Line (Graph k q n (i+1))).sheaf ⟶ (R' x).sheaf :=
  match x with
  | .A => Below.shift (inU.pre gm) (hasF.pre gp)
      (inF.pre gm) (hasU.pre gp)
  | .B => Below.shift (inF.pre gm) (hasU.pre gp)
      (inU.pre gm) (hasF.pre gp)

/-- Certificate of isomorphism off fixed subspaces.
`over` a base plane left implicit via a. -/
structure Off (q) [Power k q] (f : Y ⟶ X) (a : X ⟶ Plane k n i) : Prop where
  dense : Dense (fixedPts q a)ᶜ
  over {B : CommAlgCat.{0} k} (x : X B)
      (h : ∀ p, point x p ∉ fixedPts q a) :
    ∃! y, f.app y = x

open Finset

variable (k q n i)

/-- Degree term at step j. Factors numbered from 0. -/
def term (u j : ℕ) (r : Rational k q n (i+1)) : ℝ :=
  let Z := piece (gu (q := q)) r
  deg Z.space (bc Z.ι
    (∏ a ∈ (range (n-1)).erase j,
      c (((if a < j then R' else L) (if a < u then .A else .B)).cls)))

/-- Localized change of degrees, for index i+1. -/
structure Certificate : Prop where
  -- Graph geometry
  model : Model (Graph k q n (i+1)) (n-1)
  dense : Dense (fixedPts q (gu (k := k) (n := n) (q := q) (i := i+1)))ᶜ
  minusOff : Off q (gm (k := k) (n := n) (q := q) (i := i+1)) um
  plusOff : Off q (gp (k := k) (n := n) (q := q) (i := i+1)) up
  locus : ClosedImm (fixed q (gu (k := k) (n := n) (q := q) (i := i+1))).ι
  zero {B : CommAlgCat.{0} k} (x : Graph k q n (i+1) B) (b : Letter) :
    (compare b).appL x = 0 ↔ (fixed q gu).mem x
  pieceModel (r : Rational k q n (i+1)) :
    Model (piece (gu (q := q)) r).space (n-2)
  -- Projection formula
  minusDegree (a : R (Minus k q n (i+1))) (h : a ∈ I _ ^ (n-1)) :
    deg _ (bc gm a) = deg _ a
  plusDegree (a : R (Plus k q n (i+1))) (h : a ∈ I _ ^ (n-1)) :
    deg _ (bc gp a) = deg _ a
  -- Change per factor: sum of piece degrees
  localization (b : Letter) (a : R (Graph k q n (i+1))) (h : a ∈ I _ ^ (n-2)) :
    deg _ ((c (R' b).cls - c (L b).cls) * a) =
      ∑ᶠ r : Rational k q n (i+1), deg _ (bc (piece (gu (q := q)) r).ι a)
  -- Total and values of terms
  total (u : ℕ) (hu : u < n) :
    dplus k q n (i+1) u - dminus k q n (i+1) u =
      ∑ j ∈ range (n-1), ∑ᶠ r, term k q n i u j r
  value (u j : ℕ) (hj : j < n-1) (r : Rational k q n (i+1)) :
    term k q n i u j r = if j = i then (-1)^i else 0

end Change
end OAI.NumberTheory.Langlands.LatticeModifications.Two
