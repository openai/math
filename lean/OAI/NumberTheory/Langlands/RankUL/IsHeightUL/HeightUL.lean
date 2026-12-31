module

public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.RankUL
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter Topology
open scoped ENNReal

variable {C : Ac} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  (Q : RankPP.UL U S T)

/--
Variational ultralimit of heights: for each class, the new height is
the minimum ultralimit of height among all representatives.
-/
structure IsHeightUL (h : ∀ i, (S i).Height) (k : T.Height) : Prop where
  le {X} (p : ∀ i, (S i).pred X) {c} :
    Tendsto (fun i => h i (p i)) U.f (𝓝 c) → k (Q.cls p) ≤ c
  recover {X} (p : T.pred X) :
    ∃ q, Q.cls q = p ∧ Tendsto (fun i => h i (q i)) U.f (𝓝 (k p))

end OAI.NumberTheory.Langlands.RankUL
