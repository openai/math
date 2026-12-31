module

public import OAI.NumberTheory.Langlands.DegreesPair
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Recovery under ultralimit realizations

For Paper 9, to chain recovery claims across limit constructions. Distances
in stages are multiplied by `scale`. Objective values in stages are
multiplied by `scale ^ 2` and then recentered (subtracting a specified
constant); thus Moreau times unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology

/-- Isometric realization in an ultralimit. -/
structure UltraRealization {ι : Type*} (U : UFrame ι) (X : Type*) (Y : ι → Type*)
    [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)] where
  scale : ι → ℝ
  rep : X → ∀ i, Y i
  pos (i) : 0 < scale i
  tendsto_dist (x y : X) : Tendsto (fun i => scale i * dist (rep x i) (rep y i)) U.f (𝓝 (dist x y))

namespace UltraRealization

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
variable (R : UltraRealization U X Y)

/-- Sequence representing a point via R. -/
def Realizes (u : ∀ i, Y i) (x : X) : Prop :=
  Tendsto (fun i => R.scale i * dist (u i) (R.rep x i)) U.f (𝓝 0)

/-- Moreau values and proximal outputs are realized too. -/
structure Recovers (f : Concave X) (g : ∀ i, Concave (Y i)) (c : ι → ℝ) : Prop where
  M (x : X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => R.scale i ^ 2 * (g i).M t (R.rep x i) - c i) U.f (𝓝 (f.M t x))
  prox (x : X) {t : ℝ} (ht : 0 < t) :
    R.Realizes (fun i => (g i).prox t (R.rep x i)) (f.prox t x)

/-- Both pure and mixed degrees recovered. -/
structure RecoversPair (D : DegreePair X) (E : ∀ i, DegreePair (Y i)) (ch cv : ι → ℝ) : Prop where
  h : R.Recovers D.h (fun i => (E i).h) ch
  v : R.Recovers D.v (fun i => (E i).v) cv
  mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    R.Recovers (D.mix a b) (fun i => (E i).mix a b) (fun i => a * ch i + b * cv i)

end UltraRealization
end OAI.NumberTheory.Langlands
