module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Scanner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Fans
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Booth
public import OAI.NumberTheory.Langlands.ED.Code.Star

/-!
# The local star specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle ED ED.Code ED.Torsion Matrix
open scoped Ac

/-- Integral rows, e.g. horizontal concatenation of ± identity blocks. -/
abbrev Keys (d : Type) := Matrix (Fin 2) d ℤ

abbrev Tilt (d : Type) := Matrix d d ℤ

variable {d I J : Type}

/-- No nonzero plane direction gives the zero channel direction. -/
def Full (L : Keys d) : Prop := ∀ p : Dir, p ᵥ* L = 0 → p = 0

def toll [Fintype d] (L : Keys d) (T : Tilt d) : Mat :=
  L * T * Lᵀ

variable [Fintype d] [Fintype I] [Fintype J]

/-- Request at positive vertex, translate `i`. -/
def plusQuery (c : Config I J) (B : Mat) (L : Keys d) (j : Bool) (i : I) :
    Query d J where
  p := (c.pos j).dir ᵥ* L
  a := (c.pos j).base i ᵥ* mp L
  degree := ((c.pos j).left B 0 (mp L)).d
  u := ((c.pos j).left B 0 (mp L)).u i
  pt := (c.pos j).panel.pt

/-- Request at negative vertex, translate `i`.
Note positive external degree (number of samples added on this side). -/
def minusQuery (c : Config I J) (B : Mat) (L : Keys d) (k : Bool) (i : I) :
    Query d J where
  p := (c.neg k).dir ᵥ* L
  a := (c.neg k).base i ᵥ* mp L
  degree := ((c.neg k).right B 0 (mp L)).d
  u := ((c.neg k).right B 0 (mp L)).u i
  pt := (c.neg k).panel.pt

variable {G : Ac.{0}} [Abel G] {Y : G}

def sampleP (c : Config I J) (B : Mat) (L : Keys d) (r : Scanner d Y) (j : Bool) :
    Sb (CopiesOn Y (I × J)) :=
  batch fun i ↦ r J (plusQuery c B L j i)

def sampleJ (c : Config I J) (B : Mat) (L : Keys d) (r : Scanner d Y) (k : Bool) :
    Sb (CopiesOn Y (I × J)) :=
  batch fun i ↦ r J (minusQuery c B L k i)

/-- The scalar matrix comparing rows across an edge. -/
def edgeMap [Phases] (c : Config I J) (B : Mat) (s : K0 →+* Mor Y Y) (j k : Bool) :
    Mor (CopiesOn Y (I × J)) (CopiesOn Y (I × J)) :=
  (Col.copies _ Y).lin (Col.copies _ Y) s (of (wire B 0 (c.pos j) (c.neg k)))

def rates (c : Config I J) (B : Mat) : Prices :=
  let left (j) := (c.pos j).left B 0 (1 : Rows (Fin 2))
  let right (k) := (c.neg k).right B 0 (1 : Rows (Fin 2))
  { m j := Fintype.card I * (left j).d.toNat
    n k := Fintype.card I * (right k).d.toNat
    r := (-B.det).toNat
    U j := -(left j).width
    V k := -(right k).width
    W := centerWidth B }

variable [Division] [TorsionData] [Phases]

/-- For a fixed pre environment and full rows, a local scanner must
support the pre stars. -/
def GeoPre (L : Keys d) (s : K0 →+* Mor Y Y) (r : Scanner d Y) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Config I J) (B : Mat),
    c.OK B →
      LocalPre Y (rates c B).m (rates c B).n
        (CopiesOn Y (Middle B))
        (sampleP c B L r)
        (sampleJ c B L r)
        (edgeMap c B s)

/-- For a fixed post environment and full rows, a local scanner must
support the post stars with tilt `T`. -/
def GeoPost (L : Keys d) (T : Tilt d) (s : K0 →+* Mor Y Y) (r : Scanner d Y)
    (sale : Sales Y) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (c : Config I J) (B : Mat),
    c.OK B → c.OK (B + toll L T) →
      LocalPost (sale (Col.num (I × J))) (rates c (B + toll L T))
        (sampleP c B L r)
        (sampleJ c B L r)
        (edgeMap c B s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
