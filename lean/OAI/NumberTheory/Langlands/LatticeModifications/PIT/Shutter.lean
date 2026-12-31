module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Film
public import OAI.NumberTheory.Langlands.ULPlan.Total
public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Short snapshot at a ratio

A window (ambient object with two cuts) determines a short value:
the depth quotient of the defect, hence an object of the short coefficient
heart. A raw map between windows determines a span between their
snapshots. This lets one define reading arrows in the ultralimit of the
short hearts; in good situations the first projection is iso there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

structure Port (p : Film) where
  X : p.C
  hi : Sb X
  lo : Sb X

namespace Port

variable {p : Film}
variable (a b : Port p)

abbrev value : p.Short.C :=
  p.skim (a.hi.defect a.lo)

def proj : Mor a.hi.obj (p.incl a.value) :=
  (a.lo.proj.push a.hi).lift (a.hi.incl ≫ₐ a.lo.proj) (by
    rw [Mor.range_seq, Sb.range_incl]) ≫ₐ
      (p.depth (a.hi.defect a.lo)).range.proj

variable (f : Mor a.X b.X)

/-- Pair in the two highs obeying the arrow. -/
def matchPair : Sb (bip a.hi.obj b.hi.obj) :=
  (bip.desc (a.hi.incl ≫ₐ f) (-b.hi.incl)).ker

/-- Span graph as subobject in the ambient heart. -/
def line : Sb (bip (p.incl a.value) (p.incl b.value)) :=
  (bip.map a.proj b.proj).push (a.matchPair b f)

/-- Span vertex in the short heart. -/
@[instance_reducible]
def peak : p.Short.C :=
  ⟨(a.line b f).obj,
    Film.Clear.sub (p.clear.add a.value.2 b.value.2) (a.line b f).incl_monic⟩

def low : Mor (a.peak b f) a.value :=
  p.clear.liftMor ((a.line b f).incl ≫ₐ bip.fst)

def high : Mor (a.peak b f) b.value :=
  p.clear.liftMor ((a.line b f).incl ≫ₐ bip.snd)

end Port

variable [Serre.Available.{0}]
variable {I : Type} (U : UFrame I)

/-- Measured family limit as a heart. -/
@[instance_reducible]
def glass (H : I → Heart) : Heart where
  C := (U.ranked (fun i => (H i).C)).cat

abbrev amber (p : I → Film) : Heart :=
  glass U (fun i => (p i).Short)

abbrev resin (p : I → Film) :=
  U.ranked (fun i => (p i).Short.C)

abbrev Ports (p : I → Film) := ∀ i, Port (p i)
variable {p : I → Film} (a b : Ports p)

def pixel : (amber U p).C :=
  (resin U p).totalObj (fun i => (a i).value)

open Classical in
def flash (f : ∀ i, Mor (a i).X (b i).X) : Mor (pixel U a) (pixel U b) :=
  let l := (resin U p).totalMap _ _ fun i => (a i).low (b i) (f i)
  let r := (resin U p).totalMap _ _ fun i => (a i).high (b i) (f i)
  Classical.epsilon fun g => l ≫ₐ g = r

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
