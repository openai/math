module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint

/-!
# Warmup dictionary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Packet

variable {t : Terrain} {A : Arith} {P : PrimePlaces A} {l : ℝ} {T : ETape P l}

/-- Pure priceable glyph named in the station. -/
structure Word (t : Terrain) (T : ETape P l) (m : ℝ) where
  x : Glyph t T
  pure : x.Pure .broad
  cheap : x.Cheap .broad m

structure Bright (t : Terrain) (T : ETape P l) (m : ℝ) extends Word t T m where
  ink (p : t.good) : Ink t T p
  spec (p) : (ink p).For .broad x

structure Lit (t : Terrain) (T : ETape P l) (m : ℝ) extends Bright t T m where
  flat (p) : (ink p).Flat .broad
  backed : x.Backed .broad

def Bright.Splits {m} (u v : Bright t T m) (p : t.good) (n : ℤ) (w : Word t T m) :=
  (u.ink p).Splits (v.ink p) .broad n w.x

/-- Include all backed glyphs. -/
def dictionary (t : Terrain) (T : ETape P l) : Roster where
  V a := Word t (T.array a) T.mult
  S a := Bright t (T.array a) T.mult
  H a := Lit t (T.array a) T.mult
  sv := Bright.toWord
  hs := Lit.toBright

def edition (t : Terrain) (T : ETape P l) : Paint (dictionary t T) t T where
  glyph := Word.x
  ink p _ s := Bright.ink s p

lemma warm (t : Terrain) (T : ETape P l) : (edition t T).Warm .broad :=
  ⟨Word.pure, Word.cheap, fun p _ x => Bright.spec x p, fun p _ x => Lit.flat x p, Lit.backed⟩

/-- Broad slot. -/
structure Page (t : Terrain) (l : ℝ) where
  box : t.Frame l
  w : ℝ
  broad : box.val.mass < w

/-- Normalized slot lattices L, with normalized levels written on each page. -/
structure Atlas (T : ETape P l) (L : Page t l → Type)
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] where
  post (i : Page t l) : BoundedLatticeHom (T.S i.box i.w).Cut (L i)
  unit (i) : rk (⊤ : L i) = 1
  rk_post (i x) : rk x = rk (post i x) * (T.mult * i.box.val.mass)
  vol (i : Page t l) : 0 ≤ T.mult * i.box.val.mass
  base (B : t.Frame l) : B.val.band.len = t.L → B.val.mass < B.val.age

namespace Atlas
variable {L : Page t l → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  (a : Atlas T L)

def write (w : Word t T T.mult) (i) : L i := a.post i (w.x i.box i.w)

def Weak (X : ∀ i, L i) := ∃ w, a.write w = X

def Sharp (X : ∀ i, L i) :=
  ∃ b : Bright t T T.mult, a.write b.toWord = X

def LitUp (X : ∀ i, L i) :=
  ∃ b : Lit t T T.mult, a.write b.toWord = X

def Splits (p : t.good) (n : ℤ) (X Y Z : ∀ i, L i) : Prop :=
  ∃ (u v : Bright t T T.mult) (w : Word t T T.mult),
    a.write u.toWord = X ∧ a.write v.toWord = Y ∧ a.write w = Z ∧
    u.Splits v p n w

variable {a} {X : ∀ i, L i}

lemma LitUp.sharp (h : a.LitUp X) : a.Sharp X := ⟨h.choose.toBright,h.choose_spec⟩

lemma Sharp.weak (h : a.Sharp X) : a.Weak X := ⟨h.choose.toWord,h.choose_spec⟩

lemma LitUp.weak (h : a.LitUp X) : a.Weak X := h.sharp.weak

end Atlas

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
