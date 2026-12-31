module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BinaryDefs

/-!
# Elementary score predicates for graph gates

* `Steady`: a strict arrow whose tangent rank everywhere agrees with its rank.
* `Shield`: the inversion and pole condition of `fc:binary:denominator`.
* `Capped`: a surjective strict arrow satisfies the wandering and compact-place
  *cokernel* conditions towards proving a pole bound.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology
open scoped Ac ENNReal

variable {G : Ground} {A : Arena G} {M : Type} {k : Type} [Field k]

namespace Scores

structure Steady (s : Scores A M) (r : ℝ) (f : M) : Prop where
  strict : s.Strict f
  rank : s.rank f = r
  tan (p) : s.rank (s.tan p f) = r

end Scores

namespace Wires

variable (W : Wires A k) {X Y : W.C}

/-- Full-rank strict inclusion. -/
abbrev FirmIn (f : Mor X Y) : Prop := W.score.Steady (W.size X) f

/-- Full-rank strict surjection. -/
abbrev FirmOut (f : Mor X Y) : Prop := W.score.Steady (W.size Y) f

/-- Inversion and pole condition of a denominator (2). -/
def Shield (U : Pattern G.Z) (d : G.Z → G.Z → Mor X Y) : Prop :=
  ∀ x y, U (x / y) = 0 →
    ∃ e : IsoA X Y, e.hom = d x y ∧ W.score.Pole U x y e.inv

/-- Window cokernel length, nonnegative for a strict arrow and nonnegative duration. -/
noncomputable def cokernelLength (χ : G.Pt) (t : ℝ) (f : Mor X Y) : ℝ :=
  t * (W.size Y - W.score.q (A.inc χ) t f)

/-- Length estimate for a generically surjective arrow. Includes stabilization
when a finite duration cap `d` is given. The bound `bill` on cokernel length
records the exact supremum even if no finite cap specified. -/
structure Capped (d bill : G.Pt → ℝ≥0∞) (f : Mor X Y) : Prop where
  strict : W.score.Strict f
  rank : W.score.rank f = W.size Y
  wandering {p} : A.Wandering p → W.score.q p 0 f = W.size Y
  bound (χ t) : 0 ≤ t → ENNReal.ofReal (W.cokernelLength χ t f) ≤ bill χ
  tends (χ) : Tendsto (fun t => ENNReal.ofReal (W.cokernelLength χ t f)) atTop (𝓝 (bill χ))
  settled (χ t) : 0 ≤ t → d χ ≤ ENNReal.ofReal t →
    ENNReal.ofReal (W.cokernelLength χ t f) = bill χ

end Wires

end OAI.NumberTheory.Langlands.FundamentalCurve
