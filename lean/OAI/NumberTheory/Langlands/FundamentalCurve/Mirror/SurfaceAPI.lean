module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Lines
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Target
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API
public import OAI.NumberTheory.Langlands.Degree.CompatDefs

/-!
# Surface section systems and their consequences

`Realizes`: geometric hypothesis. Sampling instruments on lines and
a simpler surface geometry: one can impose conditions along one graph
at a time (cf. cited BSDRank Lemma 10.22).

`SurfaceTheory`: interface for getting parallelogram and compatibility
laws from this geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open scoped NNReal
open Filter

variable {L V : Type} [CompleteLattice L] [Ranked L]


open Random

/-- A surface state -- space of sections, recorded only via its rank
and evaluation image cuts. -/
structure Sections (T L : Type) where
  mass : ℝ
  read : T → T → L

variable {T H : Type} [AddCommGroup T]

def Sections.horiz (s : Sections T L) (z : T) : T → L :=
  fun t => s.read t z

def Sections.graph (s : Sections T L) (r : ℤ) (t : T) : T → L :=
  fun z => s.read (line r t z) z

/-- Surface system. Allowed states can be constrained along any graph
line, at a cost controlled by the line instrument. Note `r=0` corresponds
to a vertical line. -/
structure System (A : Instrument T L H) (B : ℤ → Instrument T L H)
    (w : Twist) (d : ℝ) (S : Sections T L → Prop) : Prop where
  full : ∃ s, S s ∧ d ≤ s.mass
  detects {s} : S s → s.read ≤ ⊥ → s.mass ≤ 0
  restrict {s} : S s → ∀ z, ∃ h, A.wt h = w.c ∧ s.horiz z ≤ A.read h (s.horiz z)
  impose {s} : S s → ∀ (r : ℤ) (t : T) (F : L),
    ∃ h, (B r).wt h = w.line r ∧
      ∃ u, S u ∧ u.read ≤ s.read ∧ (∀ z, u.graph r t z ≤ F) ∧
        s.mass - u.mass ≤ (B r).mass h (s.graph r t) -
          (B r).mass h (s.graph r t ⊓ fun _ => F)

variable [CutOK L] [AddCommGroup V] (M : MirrorData L V)

/-- Surface geometry input. In applications `T` is also infinite. -/
structure Realizes (I : V → ℕ → Instrument T L H) : Prop where
  torsion : IsAddTorsion T
  roots : RootCounts T
  probes (x : V) : Probes (I x) (M.d x)
  systems (x y : V) : ∃ Q, M.Polar x y Q ∧ ∃ K : ℤ, ∀ᶠ n : ℕ in atTop,
    ∀ w : Twist, |w.d| + K * (n : ℤ)^2 ≤ w.c → |w.d| + K * (n : ℤ)^2 ≤ w.e →
      ∃ S, System (I x n) (fun r => I (y + r • x) n)
        w (M.det x y ((n : ℝ)^2) Q w) S

/-- Euler lower bound with graph charges, even nonregular if each is
finite along its own slope. -/
def SurfaceLaw : Prop :=
  ∀ (x y : V) {ι : Type} [Fintype ι] (s : ι → ℝ≥0) (r : ι → ℤ) (F : ι → L),
    (∀ i, M.d (y + r i • x) (F i) ≠ ⊥) →
      M.graphEuler x y s r F ≤
        (M.tilted y (rear s r) F).lovasz (M.tilted x s F).hn

/-- Compatibility with arbitrary positive semidefinite charges on
regular cuts. -/
def CompatLaw : Prop :=
  ∀ (x y : V) {ι : Type} [Fintype ι] (s t : ι → ℝ≥0) (h : ι → ℝ) (F : ι → L),
    (∀ i, M.regular (F i)) → (∀ i, h i ^ 2 ≤ (s i : ℝ) * t i) →
      (M.tilted x s F).Compat (M.tilted y t F) (M.tiltedEuler x y s t h F)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

class SurfaceTheory : Prop where
  surface {L V : Type} [CompleteLattice L] [Ranked L] [CutOK L] [AddCommGroup V]
    {T H : Type} [AddCommGroup T] [Infinite T] {I : V → ℕ → Random.Instrument T L H}
    {M : MirrorData L V} :
    M.Basic → M.Realizes I → M.SurfaceLaw
  quad {L V : Type} [CompleteLattice L] [Ranked L] [CutOK L] [AddCommGroup V]
    {M : MirrorData L V} :
    M.Basic → M.SurfaceLaw → M.QuadLaw
  compat {L V : Type} [CompleteLattice L] [Ranked L] [CutOK L] [AddCommGroup V]
    {M : MirrorData L V} :
    M.Basic → M.SurfaceLaw → M.CompatLaw

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
