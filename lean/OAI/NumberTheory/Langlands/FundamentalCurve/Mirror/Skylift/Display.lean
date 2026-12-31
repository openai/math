module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Survey
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Fragments

/-! Marker solution on a single word. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open ED Code Torsion Marker Matrix
open scoped Space

namespace Skylift

variable {X : I → C} {A : D} (s : Skylift h κ X A)
variable {n Λ : Type} (r : ∀ i, κ i → Λ) (T : Shifts Λ n)
variable (c : ∀ i, Glass n Λ (X i))


abbrev probes p d u (i : I) := ((c i).R p).tape d u

abbrev reels (l) : Survey.Curves n (s.cell r l).obj :=
  fun p d u => s.piece r (probes c p d u) l

/-- Matching to external gauge. -/
def mounts (l) (a) (v : Mor (s.cell r l).obj (s.cell r l).obj) :=
  ∃ f, s.Goes s (fun i => (c i).slide l 0 a) f ∧
    (s.cell r l).incl ≫ₐ f = v ≫ₐ (s.cell r l).incl

variable [Fintype n]

/-- Offset moments. -/
structure Balanced [Fintype Λ] : Prop where
  symm l : (T l).IsSymm
  mean p : ∑ l, (deg (T l) p : ℝ) * rk (s.cell r l) = 0
  moment (L B) : ∑ l, ((shifted T L B l).det : ℝ) * rk (s.cell r l) =
    (B.det : ℝ) * ∑ l, rk (s.cell r l)


variable [Phases] [Division] [TorsionData] [Space D]

/-- Display for one label. -/
structure Display (l : Λ) (b : Bundle n (s.cell r l).obj) : Prop where
  showpiece : ∃ v, Survey.Shows T l (s.reels r c l) v b
  mount a : s.mounts r c l a (b.V a)
  start : b.V 0 = aid _

/-- Grade rank estimate for prices. -/
def Expense {J : Type} [Fintype J] (p d u) (e : J → P) (i) :=
  ∑ k, |rk ((((s.list J).gr i).cut k).push (samples (probes c p d u) e i)) -
    (d + deg (T (r i k)) p : ℝ) * rk ((s.gr i).split.block k)|

structure Captures : Prop where
  display (l) : ∃ b, s.Display r T c l b
  expense {J : Type} [Fintype J] (q : Hull.Query n J) :
    q.Good 0 → (∀ k, q.Good (T k)) →
    Tendsto (s.Expense r T c q.p q.degree q.u q.pt) U.f (𝓝 0)

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
