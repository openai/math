module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia

/-!
# Posted measurement

The plaque-style script. Formula certificate API. Geometric consumers
can use this for individual plaques even when they are not doing
subunion refinement.

* `Post`: supports and horizontal directions.
* `Holds`: formulae for a script (arbitrary script syntax).
* `Link`: posted supports agree through geometric refinement.

Sign convention: `v f` is relaxation of fee f; its symbol
denotes differentiation in the direction of a positive effective
divisor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

/-- Symbols and supports for a plaque-style measurement.

* h: horizontal directions for formal line classes;
* g: outer (complement) support;
* f: fee on target.
-/
structure Post {α : Type} (a : Regalia α) (P : Desk) where
  h : α → P.ι → ℝ
  g : P.E
  f : P.E

namespace Post
variable {α : Type} {a : Regalia α} {P Q : Desk}
  (p : Post a P)

def x (i) := P.deriv (p.h i)
def fee := P.deriv (P.v p.f)
def nrm := a.normal p.x 0
def shell := p.nrm - a.normal p.x p.fee

/-- Posted script. -/
structure Holds (s : P.Script) : Prop where
  outer : P.Formula s [p.g] p.shell
  win : P.Formula s [p.f] p.nrm

def Covers := Dom P.top (p.g + p.f)

/-- Agreement through refinement. We ask symbol agreement on top
for convenience. -/
structure Link (q : Post a Q) (k : P.Hom Q) : Prop where
  g : Dom q.g (k.depth p.g)
  f : Dom q.f (k.depth p.f)
  lines (i) : Q.ZeroOn [Q.top] (k.poly (p.x i) - q.x i)
  fee : Q.ZeroOn [Q.top] (k.poly p.fee - q.fee)

/-- The overlap relation. -/
def Fits := P.ZeroOn [p.g,p.f] (p.shell - p.nrm)

/-- For when we want a canonical script rather than using a preexisting one. -/
def script : P.Script := [(p.g,p.shell),(p.f,p.nrm)]

end Post
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
