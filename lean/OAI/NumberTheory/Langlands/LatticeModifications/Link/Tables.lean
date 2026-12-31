module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Fret
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till

/-!
# Polynomialization on the contact cone: API

Construct polynomials of the prescribed multidegrees on the full
displacement cone, reading the signature prices on their bands.
We just use valuation-level specifications. `Fret` records what
we need over the bands themselves, and `pull` records homogeneity
on scaling the vectors, with `vanish` for zero vectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
    {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)

def cell {A : R.Alg} (δ : R.meadow S.Rung A) (j : S.Panel) (i : S.Seat j) : A :=
  core.proj R.p A (δ (toRung ⟨j.1, j.2, i⟩))

/-- Chosen bases; since the panel lines are quotients, each `vec j`
is unimodular. -/
structure Harness {A : R.Alg} (y : S.sailSpace A) where
  e (j : S.Panel) : (S.sailLine j).Frame y

def Harness.vec {A : R.Alg} {y : S.sailSpace A} (e : Harness y)
    (j : S.Panel) (i : S.Seat j) : A :=
  (e.e j).coeff ((S.sailQ j).app y (Pi.single i 1))

structure Bridle {A : R.Alg} (y : S.sailSpace A) (δ : R.meadow S.Rung A)
    extends Harness y where
  m (j : S.Panel) : A
  eqn (j i) : cell δ j i = m j * toHarness.vec j i

structure Tables (O : Layer S) (B I : Type) where
  polynomial : B → I → ((O.space ×ₛ R.meadow S.Rung) ⟶ R.line)
  rate : B → I → ℝ

namespace Tables

variable {B I : Type}

structure Cash (t : Tables O B I) : Prop where
  pos (b i) : 0 < t.rate b i
  rat (b i) : Till.Cash (t.rate b i)

def trillAt (t : Tables O B I) (A : ValEnv R.k) (d : ℝ)
    (x : O.space A.R) (δ : R.meadow S.Rung A.R) (b : B) (i : I) : ℝ :=
  trill A (t.rate b i) d (core.proj R.p _ ((t.polynomial b i).app (x,δ)))

structure Reads [LinearOrder I] (t : Tables O B I)
    (l : Lace (w.sailModel O h).special.gd B I) (g : B → S.Panel → ℝ)
    (q : Inspection (w.sailModel O h).space)
    (c : B → I → q.ι) : Prop extends t.Cash where
  fret (b i) : Fret (X := (w.sailModel O h).farm) l q (c b i) (t.rate b i) b i
  vanish (A : ValEnv R.k) (alg : IsAlgClosed A.K)
    (x : (w.sailModel O h).space A.R) (δ : R.meadow S.Rung A.R)
    (e : Bridle ((w.sailView O h).app x) δ) (zero : ∃ j, e.m j = 0) :
    ∀ d b i, t.trillAt A d ((w.sailModel O h).map.app x) δ b i = d
  pull (A : ValEnv R.k) (alg : IsAlgClosed A.K)
    (x : (w.sailModel O h).space A.R) (δ : R.meadow S.Rung A.R)
    (e : Bridle ((w.sailView O h).app x) δ) (nz : ∀ j, e.m j ≠ 0) :
    ∃ a, q.over.app a = x ∧ ∀ d b i,
      let v := ∑ j, g b j * A.val (A.ι (e.m j))
      t.trillAt A d ((w.sailModel O h).map.app x) δ b i =
        v + trill A (t.rate b i) (d-v) (q.coord (c b i) a)

end Tables

class TablesLaw (S : Shape R) : Prop where
  sew {O : Layer S} (plain : IsIso O.forget)
    {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    (season : (w.sailModel O h).Season S.sailDim)
    {B I : Type} [Finite B] [LinearOrder I] [Finite I]
    (l : Lace (w.sailModel O h).special.gd B I) (v : l.Valid)
    (p : S.Panel → ℝ) (g : B → S.Panel → ℝ)
    (pos : ∀ b j, 0 < g b j) (rat : ∀ b j, Till.Cash (g b j))
    (eqn : ∀ b, l.horiz b = w.billS O h p (g b)) :
    ∃ t q c, Tables.Reads w h t l g q c

class HarnessLaw (S : Shape R) : Prop where
  unit (A : ValEnv R.k) (y : S.sailSpace A.R) (e : Harness y) (j) :
    ∃ i, IsUnit (e.vec j i)
  lift (A : ValEnv R.k) (alg : IsAlgClosed A.K) (δ : R.meadow S.Rung A.R) :
    ∃ y, Nonempty (Bridle y δ)
  jib {f : Fan S} (v : f.Jib) (A : ValEnv R.k)
    (x : f.yachtOpen.space A.R) (e : ∀ j, ((f.yachtEll j).pull f.yachtOpen.ι).Frame x) :
    ∃ b : Bridle (f.toSail.app (f.yachtOpen.ι.app x)) (v.delta.app x),
      ∀ j, b.m j = (e j).coeff ((v.v j).eval x)

end OAI.NumberTheory.Langlands.LatticeModifications.Link
