module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportArray
public import OAI.NumberTheory.Langlands.PPTerm.Term

/-!
# Naming glyphs

A warmup names weak, strong and horizontal glyphs; we don't need the names
injective. Parameters independent of slot. The pitch index on readings is
*relative*. See `Glyph`, `Ink`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- A physical interpretation. -/
structure Paint (σ : Roster) (t : Terrain) (T : ETape P L) where
  glyph {a} : σ.V a → Glyph t (T.array a)
  ink (p : t.good) {a} : σ.S a → Ink t (T.array a) p

namespace Paint

variable {σ : Roster} {t : Terrain} {T : ETape P L} (g : Paint σ t T)

/-- Warmup validity, see `Glyph`. For compatibility at wide slots only
(though data given everywhere) use `Zone.broad`. -/
structure Warm (z : Zone) : Prop where
  pure {a} (x : σ.V a) : (g.glyph x).Pure z
  cheap {a} (x : σ.V a) : (g.glyph x).Cheap z T.mult
  for_ink (p) {a} (x : σ.S a) : (g.ink p x).For z (g.glyph (σ.sv x))
  flat (p) {a} (x : σ.H a) : (g.ink p (σ.hs x)).Flat z
  backed {a} (x : σ.H a) : (g.glyph (σ.hv x)).Backed z

/-- Split measurement identity. -/
def Split (z : Zone) (p : t.good) (i : ℤ) (u v : σ.S Mat.one)
    (x : σ.V Mat.one) : Prop :=
  (g.ink p u).Splits (g.ink p v) z i (g.glyph x)

variable (B : t.Frame L) (w : ℝ)

/-- Generic variable reading, in predicate formalism. -/
def generic {a} (x : σ.V a) : (T.S B w).arrayPP.pred a := g.glyph x B w

/-- Generic term reading (generator extension by positive primitive operations). -/
def gen {a} (e : PPTerm σ.V a) : ((T.S B w).array a).Cut :=
  e.eval (S := (T.S B w).arrayPP.toRawPP) (g.generic B w)

variable (p : t.good) (l h : ℝ)

/-- Joint pitch variable reading. -/
def pitched {a} (x : σ.Local a) :
    ((P.place p).arrayPP l h (T.S B w)).pred a :=
  g.ink p x.2 x.1 B w l h

/-- Joint pitch term reading. -/
def joint {a} (e : PPTerm σ.Local a) :
    Sb (P.reduce p l h ((T.S B w).array a).obj) :=
  e.eval (S := ((P.place p).arrayPP l h (T.S B w)).toRawPP)
    (g.pitched B w p l h)

end Paint

end OAI.NumberTheory.Langlands.GaloisReciprocity
