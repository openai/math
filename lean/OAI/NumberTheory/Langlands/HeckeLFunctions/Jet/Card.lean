module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Reduction
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Compare

/-!
# Environment for the diagonal jet calculation

Build the functor for the exact single-jet argument (`Drum`) as the
composition j (at m) of pullback, reduction against a negative line,
and sections of the reduction. `Card` gathers input hypotheses;
`Link` also tracks comparisons. This interface connects the
surface geometry (`Rig`) to the abstract jet calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith} {P : S.Paint R} {P' : S'.Paint R'}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ}

def tapes {F : TFun C R.B} (s : Seat F) (t : CohomTape C) : CohomTape s.H where
  T hw := s.wire (t.T hw)
  rad a _ _ hu hv := s.wire.map (t.rad a hu hv)

/-- Pull the paint geometry to the fresh geometry U, where we have
a horizontal seat s and cohomology. -/
structure Site (P : S.Paint R) (t : CohomTape C) where
  U : Arith
  coherent : U.Coherent
  wire : TFun C U.B
  F : BasedMap P.F wire
  s : Seat wire
  c : Cohom s.i (tapes s t)
  capacity w X : U.capacity w (F.c X) = R.capacity w X
  seat : s.Good
  complete : LengthComplete s.H
  good : c.Good Set.univ
  rr : c.RR

namespace Site
variable (V : Site P t)

abbrev up := V.s.wire.seq (incT V.s.H)

abbrev mid := V.F.c.seq (V.c.H0 0)

end Site

structure Card (P : S.Paint R) (t : CohomTape C) (p : Nat.Primes) (m : ℝ) extends Site P t where
  u : U.UnitForm
  clean : Clean F.toMap u m
  pos : 0 < m
  mass : S.sys.mass (t.T pos) = m
  /-- We need radix on reduced cohomology to be monic on wires. -/
  radial (X) : ((c.H0 m).map ((red u).app (s.i (s.wire X)))).IsIso →
    ((c.rad0 p 0 m).app (reduce u (s.i (s.wire X)))).Monic
  /-- The diagonal sending horizontal cuts to paint cuts. -/
  send : s.wire.wireSys.Emb S.sys
  clear {X} (a : S.Cut X) : (P.bundle X).Clear (P.chip a) →
    ∃ b, send b = a ∧ s.sub b = F.sub ((P.bundle X).sat (P.chip a))

namespace Card

open CategoryTheory.Langlands

variable (K : Card P t p m)

abbrev H : C := t.T K.pos

abbrev reduced (w) := (reduce K.u).seq (K.c.H0 w)
abbrev j (w) := K.F.c.seq (K.reduced w)

abbrev drum : Drum R.C (Prolongation K.s.H) where
  mid := K.mid
  high := K.j m
  num := ((K.c.rad0 p 0 m).seq ((red K.u).post (K.c.H0 m))).pre K.F.c

end Card

namespace Site

set_option backward.isDefEq.respectTransparency.types false in
/-- Add axes to fresh geometry; compare cohomology. -/
structure Link (V : Site P t) (W : Site P' t) where
  h : BasedTMap V.wire W.wire
  e : Seat.Change V.s W.s h
  cmp : V.c.Comparison W.c e.f e.scales h.cT e.over (fun _ => e.iso.app _) Set.univ

/-- The special case with old geometry unchanged, for comparing the
usual unary sections with sections in the fresh geometry. -/
def Adds (V W : Site P t) : Prop :=
  ∃ L : V.Link W, Nonempty (AI (V.F.c.seq L.h.c) W.F.c)

end Site

/-- Now add axes to both old and fresh geometry, compatibly. -/
structure Card.Link (K : Card P t p m) (K' : Card P' t p m)
    (f : BasedTMap P.F P'.F) (j : S.Shift S') extends Site.Link K.toSite K'.toSite where
  χ : AI (K.F.c.seq h.c) (f.c.seq K'.F.c)
  comm (A : C) :
    (χ.app (wb P A)).hom ≫ₐ K'.F.c.map (f.ciso A).hom ≫ₐ (K'.F.ciso A).hom =
    h.c.map (K.F.ciso A).hom ≫ₐ (h.ciso A).hom
  ideal : MapsIdeal K.u K'.u h.c
  sends {A : C} (b : Sb (K.s.wire A)) :
    K'.send ((e.iso.app A).hom.push (e.f.sub b)) = j.cut (K.send b)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
