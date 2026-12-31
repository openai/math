module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return
public import OAI.NumberTheory.Langlands.Normalized
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Comparison criterion for toric return (i)

Interface used by the comparison side of the proof. One operator serves
all active probes below arbitrary score/weight bounds. The probe is
abstract as far as the comparison construction is concerned; in the
application it comes from torsion readings and Fourier localisation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp MeasureTheory
open scoped Ac

section Products
variable {C : Ac} [Tensor C]

@[implicit_reducible]
def cols : ∀ {d : ℕ}, (Fin d → C) → C
  | 0, _ => tUnit C
  | _+1, X => X 0 ⊗ₒ cols (Fin.tail X)

def colBox [Abel C] :
    ∀ {d : ℕ} {X : Fin d → C}, ((j : Fin d) → Sb (X j)) → Sb (cols X)
  | 0, _, _ => ⊤
  | _+1, _, x => (x 0).tensor (colBox (Fin.tail x))

variable {R : Arith}

def colIso : ∀ {d : ℕ} (E : Fin d → R.Bundle),
    IsoA (R.η (cols fun j => (E j).obj)) (cols fun j => (E j).gen)
  | 0, _ => R.unit.iso
  | _+1, E => (R.ηT.mul ..).symm.trans ((E 0).iso.tensor (colIso (Fin.tail E)))

@[implicit_reducible]
def colB {d : ℕ} (E : Fin d → R.Bundle) : R.Bundle where
  obj := cols fun j => (E j).obj
  gen := cols fun j => (E j).gen
  iso := colIso E
  isBundle := by
    induction d with
    | zero => exact R.unit.isBundle
    | succ d ih =>
      have : IsBundle (cols (Fin.tail fun j => (E j).obj)) := ih (Fin.tail E)
      rw [cols]
      infer_instance

end Products

variable {R : Arith}

section Lift

/-- Twice the fee plus length difference, excluding duration normalization.
Used in rank units where v has weight 1. -/
def due (v : R.Place) (T : ℝ) (A : R.Bundle)
    (Y : Sb (v.reduce (-T) 0 A.obj)) (X : A.Cut) : ℝ :=
  v.len Y.obj + v.len (sp v T A X).obj - 2 * v.len (Y ⊓ sp v T A X).obj -
    2 * (A.d X).toReal

/-- Lifting cost on local cuts (not divided by duration or rank). -/
def dueMin (v : R.Place) (T : ℝ) (A : R.Bundle)
    (Y : Sb (v.reduce (-T) 0 A.obj)) : ℝ :=
  ⨅ X : {X // A.Rational X}, due v T A Y X.1

variable [Coherent R]

/-- Step or bounded flag cost. -/
def levy (v : R.Place) (T : ℝ) (A : R.Bundle) (F : Score A.Cut) : ℝ :=
  ∫ t, dueMin v T A (sp v T A (F.ge t))

/-- Normalized lifting cost. -/
def tax (v : R.Place) (T : ℝ) (A : R.Bundle) (F : Score A.Cut) : ℝ :=
  levy v T A F / (T * A.rank)

end Lift

/-- A register. -/
structure Alive (E : R.Bundle) : Prop where
  neutral : E.Neutral
  pos : 0 < E.rank

def Free [Coherent R] (E : R.Bundle) (f : Score E.Cut) : Prop :=
  ∀ t : ℝ, E.Clear (f.ge t)

section Rule
variable [Coherent R] {ι : Type}

/-- Neutral step flag for each sector, constant along orbits. -/
structure Allowed (Rel : ι → ι → Prop) (E : R.Bundle) (F : ι → Score E.Cut) : Prop where
  free i : Free E (F i)
  finite i : (F i).FiniteStep
  respects i j : Rel i j → F i = F j

/-- One comparison flag operator. -/
structure Booth (R : Arith) [Coherent R] (ι : Type) where
  aux : R.Bundle
  put (E : R.Bundle) : (ι → Score E.Cut) → Score (aux.tensor E).Cut

structure Booth.Laws (b : Booth R ι) (Rel : ι → ι → Prop) : Prop where
  alive : Alive b.aux
  free {E F} : Alive E → Allowed Rel E F →
    Free (b.aux.tensor E) (b.put E F)
  bounded {E F} : Alive E → Allowed Rel E F → (b.put E F).Bounded
  mean [Fintype ι] {E F} : Alive E → Allowed Rel E F →
    (b.put E F).nmean = (∑ i, (F i).nmean) / Fintype.card ι
  natural {E D F H} {g : Mor E.gen D.gen} (s : ℝ) :
    Alive E → Alive D → Allowed Rel E F → Allowed Rel D H →
    E.Integral D g →
    (∀ i t, g.push ((F i).ge t) ≤ (H i).ge (t+s)) →
    ∀ t, (aid b.aux.gen ⊗ₐ g).push ((b.put E F).ge t) ≤ (b.put D H).ge (t+s)

  widen {E F D} : Alive E → Alive D → Allowed Rel E F →
    ∀ t, (b.put (E.tensor D) (fun i => (F i).cyl D.gen)).ge t =
      (tAssoc b.aux.gen E.gen D.gen).hom.push (((b.put E F).ge t).cyl D.gen)

end Rule

open ArithmeticIntersections.Toric (Site DyadRoot)

abbrev Digits (d k : ℕ) := Fin d → DyadRoot.grid k

def sameRow {d k : ℕ} (a b : Digits d k) : Prop :=
  ∃ e : MulAut (DyadRoot.grid k), b = fun j => e (a j)

/-- Parameters of a comparison. Grid size 2^k, stack size d, axis width A. -/
structure Spin where
  u : ℝ
  d : ℕ
  A : ℚ
  k : ℕ

namespace Spin

abbrev posn (s : Spin) := Digits s.d s.k
def T (s : Spin) := s.u ^ 6
/-- Active weight c corresponds to comparison slot mass c/massInv. -/
def massInv (s : Spin) := s.u ^ 20

/-- Product of d horizontal registers, unchanged. -/
@[implicit_reducible] def surf (s : Spin) (H : HB R s.A) : R.Bundle :=
  colB (fun _ : Fin s.d => H.E)

/-- Product with the prescribed translations. -/
@[implicit_reducible] def shelf (s : Spin) {B : Base} {G : Type} [Finite G]
    (H : HB B.R s.A) (S : SectorRay B G) (centers : Fin s.d → ℝ) : B.R.Bundle :=
  colB fun j => H.twist S (centers j)

def tile (s : Spin) (H : HB R s.A) (a : s.posn) (w : Fin s.d → ℝ) :
    (s.surf H).Cut :=
  colBox fun j => H.pkt (.ofDyad (a j).1) (w j)

def stamp (s : Spin) (H : HB R s.A) (a : s.posn) : (s.surf H).Cut :=
  s.tile H a fun _ => s.A / (2 ^ s.k : ℝ)

end Spin

variable [Coherent R]

/-- A separating register and the shifts controlled by grid positions. -/
structure Drum (R : Arith) [Coherent R] (s : Spin) where
  watch : R.Bundle
  word : R.Bundle
  x : watch.Cut
  act (a : s.posn) : Mor (word.gen ⊗ₒ watch.gen) (word.gen ⊗ₒ watch.gen)
  f (a : s.posn) : Score word.Cut

namespace Drum

variable {s : Spin} (D : Drum R s)
abbrev pair := D.word.tensor D.watch

def K (a : s.posn) : D.pair.Cut :=
  (D.act a).push (Sb.tensor ⊤ D.x)

/-- Grid-shifted copy of x. -/
def marked (H : HB R s.A) : ((s.surf H).tensor D.pair).Cut :=
  ⨆ a, (s.stamp H a).tensor (D.K a)

/-- The long join. Uses strict threshold. -/
def tide (H : HB R s.A) (e : ℝ) : ((s.surf H).tensor D.pair).Cut :=
  ⨆ a, ⨆ (w : Fin s.d → ℝ) (_ : ∀ j, 0 ≤ w j) (_ : ∑ j, w j < e),
    (s.tile H a w).tensor (D.K a)

/-- Sector input plus active X test, with or without negative shift. -/
def test (a b : s.posn) : Score D.pair.Cut :=
  (D.f a).cyl D.watch.gen + (Score.ind (D.K b)).scale (2*s.T)

structure Good (H : HB R s.A) : Prop where
  watch : D.watch.Neutral
  watch_one : D.watch.rank = 1
  word : D.word.Neutral
  word_one : D.word.rank = 1
  rational : D.watch.Rational D.x
  acts a b : D.act a ≫ₐ D.act b = D.act (a * b)
  act_one : D.act 1 = aid _
  acts_integral a : D.pair.Integral D.pair (D.act a)
  inputs : Allowed sameRow D.word D.f
  range a : (D.f a).InRange (-(s.u ^ 11)) (s.u ^ 11)
  center a : (D.f a).mean = 0
  fixes a b t : (D.act b).push (((D.f a).cyl D.watch.gen).ge t) =
    ((D.f a).cyl D.watch.gen).ge t
  test a : (D.test a 1).d1 (D.test a a⁻¹) ≤ s.u ^ 4
  small (e : ℝ) : e ≤ 3 / s.u ^ 10 →
    nrk (D.tide H e) ≤ rk D.x + (1 / s.u ^ 8)
  cheap (e : ℝ) : e ≤ 3 / s.u ^ 10 →
    ((-3 * ((s.surf H).tensor D.pair).rank : ℝ) : EReal) ≤
      ((s.surf H).tensor D.pair).d (D.tide H e)

end Drum

variable {B : Base} [Coherent B.R] {G : Type} [Finite G]

section Bill

variable {s : Spin} (H : HB B.R s.A) (S : SectorRay B G)
  (p : Nat.Primes) (cen : Fin s.d → ℚ) (D : Drum B.R s)
  (b : Booth B.R s.posn)

def Bill (c : ℝ) (E : B.R.Bundle) (F : s.posn → Score E.Cut) : ℝ :=
  let Z := s.shelf H S fun j => cen j
  let X := E.tensor (Z.tensor D.pair)
  let cut : (b.aux.tensor X).Cut :=
    Sb.tensor ⊤ (Sb.tensor ⊤ (D.marked H))
  let Y := b.put X fun a =>
    (F a).tensor ((((D.f a).scale c).cyl D.watch.gen).lcyl Z.gen)
  tax (B.prime p) s.T (b.aux.tensor X) (Y.scale (s.massInv / c) + Score.ind cut)

end Bill

/-- The one-comparison condition at specific parameters. Only one active
term at a time appears here. Crucial is the uniformity in its surroundings. -/
def Masted (s : Spin) (H : HB B.R s.A) (S : SectorRay B G)
    (p : Nat.Primes) : Prop :=
  ∀ (cen : Fin s.d → ℚ) (D : Drum B.R s), Drum.Good D H →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ b : Booth B.R s.posn, b.Laws sameRow ∧
        ∀ c : ℝ, lo ≤ c → c ≤ hi →
          ∀ E : B.R.Bundle, Alive E →
            ∀ F : s.posn → Score E.Cut, Allowed sameRow E F →
              (∀ i, (F i).InRange (-hi) hi) →
              (∀ i, (F i).mean = 0) →
              Bill H S p cen D b c E F ≤ 1 / s.u

/-- Comparison parameter guard; only sufficiently large u is used. -/
structure Spin.OK (s : Spin) : Prop where
  u : 2 ≤ s.u
  d : 1 ≤ s.d
  A : 2 ≤ (s.A : ℝ)
  modest : Real.log (s.d * (s.A : ℝ)) ≤ s.u
  rich : (s.u * s.d * s.A) ^ 100 ≤ 2 ^ s.k

/-- Comparison criterion, with p fixed before u tends to infinity. -/
def Beacon (H : Axes B.R) (S : SectorRay B G) (σ : Set Nat.Primes) : Prop :=
  ∀ M : ℕ, ∃ p ∈ σ, M ≤ p.val ∧ ∃ U : ℝ, ∀ s : Spin, s.OK → U ≤ s.u →
    Masted s (H s.A) S p

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
