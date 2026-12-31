module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface

/-!
Reconstruction input: work with ranges in the slab as primary data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A V Y : Type} {C : Ac}

structure Site.Regular (s : Site A Y) : Prop where
  n_pos : 0 < s.n
  long : Real.log 2 ≤ s.L

def Site.period (s : Site A Y) (c : ℝ) : Band Y := Band.Ico c (c + s.L)

variable [Abel C]

/-- Local-system part at one width. -/
abbrev Grain (Y : Type) (X : Win C) :=
  ℝ → Band Y → (a b : ℝ) → Sb (X a b)

namespace Grain

variable {X X' : Win C} (g : Grain Y X) (g' : Grain Y X')
  (s : Site A Y)

structure Law [Measured C] (H : ℝ) : Prop where
  mono {w u J K} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : s.Fits K) (a b) :
    g w J a b ≤ g u K a b
  cap {w J} (hw : 0 ≤ w) (hJ : s.Fits J) {a b} (hab : a ≤ b) :
    (len C).sb (g w J a b) ≤ (b-a) * (s.n * mass w J)
  isSub {w J} (hw : 0 ≤ w) (hJ : s.Fits J) :
    Win.IsSub X (g w J)
  upper {w J} (hw : 0 ≤ w) (hJ : s.Fits J) {a b c} (hab : a ≤ b) (hbc : b ≤ c) :
    (X.ch a c b c).push (g w J a c) = g w J b c
  cover {ι : Type} [Fintype ι] {w K} (hw : 0 ≤ w) (hK : s.Fits K)
      (J : ι → Band Y) (h : Finset.univ.sup J = K) (a b) :
    (Finset.univ.sup fun i => g w (J i) a b) = g w K a b
  sheet {ι : Type} [Fintype ι] {w} (hw : 0 ≤ w)
      (J : ι → Band Y) (hJ : ∀ i, s.Fits (J i)) (hs : s.Sheet J)
      {a b} (hab : a ≤ b) :
    (len C).sb (Finset.univ.sup fun i => g w (J i) a b) =
      s.n * (b-a) * min H (∑ i, mass w (J i))
  forward {l j J K} (hl : 0 ≤ l) (hlj : l ≤ j)
      (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
      {a b} (hc : b-a ≤ (j-l) * s.ν K) :
    g l J a b ≤ g j K a b
  reverse {h j l J K} (hh : 0 < h) (hj : h ≤ j) (hl : h ≤ l)
      (hJ : s.Fits J) (hK : s.Fits K) (hp : s.Pair J K)
      {a b d} (hc : b-a ≤ (l-h) * s.ν K)
      (hd : (j+l-h) * (Real.exp K.right * s.L) ≤ d-a) :
    (X.ch a b a d).push (g j K a b) ≤ g l J a d ⊔ g (j-h) K a d

structure Step (x : Option A → ℝ) (f : Mor X X') : Prop where
  push {w J} (hw : 0 ≤ w) (hJ : s.Fits J) (a b) :
    (f.seg a b).push (g w J a b) ≤ g' w J a b
  onto (hz : s.here x = 0) {w J} (hw : 0 ≤ w) (hJ : s.Fits J) (a b) :
    (f.seg a b).push (g w J a b) = g' w J a b
  reset {p} (hp : s.addr = some p) (hx : ∀ i, i ≠ some p → x i = 0)
      {w} (hw : 0 ≤ w) (c) {a b} (hab : a ≤ b) :
    (b-a ≤ (w*s.L - x (some p))*Real.exp c →
      (f.seg a b).ker ≤ g w (s.period c) a b) ∧
    (b-a ≤ (x (some p) - w*s.L)*Real.exp c →
      g w (s.period c) a b ≤ (f.seg a b).ker)

end Grain

structure Ground (C : Ac) [Abel C] (V A Y : Type) extends Sections C V A where
  grain (v : V) (H : ℝ) : Grain Y ((sl v).slab H)

namespace Ground

variable (B : Ground C V A Y)

def joint (H : ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) :
    Sb (B.box H a) :=
  Finset.univ.sup fun i =>
    (B.read (v i) H a (a (v i)) (a (v i) + t i)).push
      (B.grain (v i) H (w i) (J i) _ _)

variable [Measured C]

def rank (H : ℝ) (a : V → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) : ℝ :=
  (len C).sb (B.joint H a v w J t)

structure Law [Fintype V] [Fintype A] (s : V → Site A Y) (rd c : ℝ) : Prop where
  reg (v) : (s v).Regular
  sections : B.toSections.Law s
  grain (v) {H} (hH : 0 ≤ H) : (B.grain v H).Law (s v) H
  step (v) {H K x} (hx : Increment H K x) :
    (B.grain v H).Step (B.grain v K) (s v) x ((B.sl v).shrink H K x)
  translate {H} (hH : 0 ≤ H) {a b} (hab : degree s a = degree s b)
      {ι : Type} [Fintype ι] (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ)
      (hw : 0 ≤ w) (hJ : ∀ i, (s (v i)).Fits (J i)) (ht : 0 ≤ t) :
    B.rank H a v w J t = B.rank H b v w J t
  bound {H} (hH : 0 ≤ H) {a} (hd : 0 ≤ degree s a)
      {t} (ht : 0 ≤ t) {w} (hw : 0 < w)
      {J : Band Y} {S M} (hJ : Narrow J S M) :
    let d := degree s a
    B.rank H a id (fun _ => w) (fun _ => J) t ≤
      H * cost w J + d * mass w J + error c H d (total s t) w S rd M

end Ground

def Reconstruction : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [Measured C] {V A Y : Type} [Fintype V] [Nontrivial V]
    [Fintype A] [Finite Y] [Nonempty Y] {s : V → Site A Y} {rd c : ℝ}
    (B : Ground C V A Y), B.Law s rd c →
    ∃ F : Surface C V A Y, F.Law s rd c

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
