module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Base

/-!
Global part of the SFR statement: sections and rank assertions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

structure Sections (C : Ac) (V A : Type) where
  sl : V → Slabs C A
  box (H : ℝ) (a : V → ℝ) : C
  raise (H : ℝ) (a b : V → ℝ) : Mor (box H a) (box H b)
  shift (a : V → ℝ) (H K : ℝ) (x : Option A → ℝ) : Mor (box H a) (box K a)
  /-- Slab dual-restriction, defined when l ≤ a v. -/
  read (v : V) (H : ℝ) (a : V → ℝ) (l t : ℝ) :
    Mor ((sl v).slab H l t) (box H a)

structure Surface (C : Ac) (V A Y : Type) extends Sections C V A where
  jets (v : V) : Jets Y (sl v)

variable {V A Y : Type} {C : Ac}

def total [Fintype V] (s : V → Site A Y) (t : V → ℝ) : ℝ :=
  ∑ v, (s v).n * t v

def degree [Fintype V] (s : V → Site A Y) (a : V → ℝ) : ℝ := -total s a

structure Sections.Law [Abel C] [Measured C] [Fintype V] [Fintype A]
    (B : Sections C V A) (s : V → Site A Y) : Prop where
  sl (v : V) : (B.sl v).Law (s v).n
  box {H} (hH : 0 ≤ H) (a) :
    len C (B.box H a) = H * max (degree s a) 0
  action (a) : Action _ (B.shift a)
  crt (a) : CRT _ (B.shift a)
  raise_self {H} (hH : 0 ≤ H) (a) : B.raise H a a = aid _
  raise_trans {H} (hH : 0 ≤ H) {a b c} (hab : a ≤ b) (hbc : b ≤ c) :
    B.raise H a b ≫ₐ B.raise H b c = B.raise H a c
  raise_shift {H K x} (hx : Increment H K x) {a b} (hab : a ≤ b) :
    B.raise H a b ≫ₐ B.shift b H K x =
      B.shift a H K x ≫ₐ B.raise K a b
  raise_epic {H} (hH : 0 ≤ H) {a b} (hab : a ≤ b) : (B.raise H a b).Epic
  vertical {H} (hH : 0 ≤ H) {a b} (hab : a ≤ b) :
    (B.raise H a b).ker =
      Finset.univ.sup fun v => (B.read v H a (a v) (b v)).range
  ch_read (v) {H} (hH : 0 ≤ H) {a : V → ℝ} {l t l' t'}
      (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    ((B.sl v).slab H).ch l t l' t' ≫ₐ B.read v H a l' t' = B.read v H a l t
  read_raise (v) {H} (hH : 0 ≤ H) {a b : V → ℝ} (hab : a ≤ b) {l}
      (hl : l ≤ a v) (t) :
    B.read v H a l t ≫ₐ B.raise H a b = B.read v H b l t
  read_shift (v) {H K x} (hx : Increment H K x) {a : V → ℝ} {l}
      (hl : l ≤ a v) (t) :
    B.read v H a l t ≫ₐ B.shift a H K x =
      ((B.sl v).shrink H K x).seg l t ≫ₐ B.read v K a l t

/-- On d ≥ 0, nondecreasing, H-Lipschitz and concave. -/
structure Shape (H : ℝ) (R : ℝ → ℝ) : Prop where
  increments {d d'} (h : 0 ≤ d) (h' : d ≤ d') :
    R d ≤ R d' ∧ R d' - R d ≤ H * (d'-d)
  concave {d d' t} (h : 0 ≤ d) (h' : 0 ≤ d') (ht : t ∈ Set.Icc 0 1) :
    t * R d + (1-t) * R d' ≤ R (t * d + (1-t) * d')

/-- Mask of at most M pieces per label in [S,5S/4] (radii). -/
structure Narrow (J : Band Y) (S M : ℝ) : Prop where
  radius : 0 < S
  one : 1 ≤ M
  pieces : J.PiecesLE M
  support : J ≤ Band.Ico (-Real.log (5*S/4)) (-Real.log S)

/-- Error of the polylog form in the theorem; absolute exponent. -/
def error (C H d T w S rd M : ℝ) : ℝ :=
  let A := 2 + rd + M + H/w + S/w*(d+T)
  w^2/S * (C * Real.log (2+A) ^ 8)

namespace Surface

variable (B : Surface C V A Y)

def test (H : ℝ) (a : V → ℝ) (v : V) (w : ℝ) (J : Band Y) (t : ℝ) :
    Mor ((B.jets v).jet w J (a v) (a v + t)) (B.box H a) :=
  ((B.jets v).emit H w J).seg _ _ ≫ₐ B.read v H a _ _

variable [Abel C] [Measured C]

/-- Rank of an arbitrary joint restriction. t is depth above floor. -/
def rank (H : ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) : ℝ :=
  (len C).rk (bipro.desc fun i => B.test H a (v i) (w i) (J i) (t i))

structure Law [Fintype V] [Fintype A] (s : V → Site A Y) (rd c : ℝ) : Prop where
  sections : B.toSections.Law s
  jets (v) : (B.jets v).Law (s v)
  rank_degree {H} (hH : 0 ≤ H)
      {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ)
      (hw : 0 ≤ w) (hJ : ∀ i, (s (v i)).Fits (J i)) (ht : 0 ≤ t) :
    ∃ R, Shape H R ∧ ∀ a, B.rank H a v w J t = R (degree s a)
  rank_bound {H} (hH : 0 ≤ H) {a} (hd : 0 ≤ degree s a)
      {t} (ht : 0 ≤ t) {w} (hw : 0 < w)
      {J : Band Y} {S M} (hJ : Narrow J S M) :
    let R := B.rank H a id (fun _ => w) (fun _ => J) t
    let d := degree s a
    let T := total s t
    R ≤ min (H*d) (mass w J * T) ∧
      R ≤ H * cost w J + d * mass w J + error c H d T w S rd M

end Surface
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
