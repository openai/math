module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Draw
public import Mathlib.GroupTheory.Torsion

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric
open scoped NNReal

namespace Instrument

variable {T L H : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]
  (I : Instrument T L H)

/-- One-probe section degree laws. -/
structure Law : Prop where
  /-- Constraint holding off a finite set holds for the images everywhere. -/
  read_bound (h Y a) : {x | ¬ Y x ≤ a}.Finite → ∀ x, I.read h Y x ≤ a
  /-- Tightening by any constraints through which the images already factor is free. -/
  tighten {h Y Z} : I.read h Y ≤ Z → Z ≤ Y → I.mass h Z = I.mass h Y
  /-- Comparing two sets of constraints differing at finitely many points. -/
  charge (h Y Z) (s : Finset T) (hsub : ∀ x ∉ s, Y x ≤ Z x) :
    I.mass h Y ≤ I.mass h Z +
      ∑ x ∈ s, (rk (I.read h Y x) - rk (I.read h Y x ⊓ Z x))
  degree_val (a) : I.degree a = I.val a
  degree_le (h a) :
    I.degree a ≤ ↑(I.mass h (fun _ => a) - (I.wt h : ℝ) * rk a)
  degree_tendsto (a) :
    Tendsto (fun h => (↑(I.mass h (fun _ => a) - (I.wt h : ℝ) * rk a) : EReal))
      (comap I.wt atTop) (𝓝 (I.degree a))

  /-- The interval call bounds the constrained rank modulo sections through `a`.
  If sections go through `b` everywhere, and through `a ≤ b` on a set of
  at least `s.card` points, twisting by `h` and then taking this rank is
  controlled by the interval call at strike `s.card - wt h - 1`. -/
  interval (h Y) {a b : L} (hab : a ≤ b) (ha : I.degree a ≠ ⊥)
      (hY : ∀ x, Y x ≤ b) (s : Finset T) (hs : ∀ x ∈ s, Y x ≤ a)
      (r : ℝ)
      (bound : ∀ c, a ≤ c → c ≤ b →
        I.degree c ≤ I.degree a + ↑(r + ((s.card : ℝ) - I.wt h - 1) * (rk c - rk a))) :
    I.mass h Y ≤ r + I.mass h (fun _ => a)

end Instrument

class API : Prop where
  law {T L H : Type} [AddCommGroup T] [Infinite T] [CompleteLattice L]
      [Ranked L] [CutOK L] {I : Instrument T L H}
      (ht : IsAddTorsion T) (hi : I.Good) : I.Law
  sampling (T : Type) [AddCommGroup T] [Infinite T]
      (ht : IsAddTorsion T) {ι : Type} [Fintype ι] (θ : ι → ℝ≥0) :
    ∃ U : Filter (Draw T θ), Sampling θ U
