module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Balanced families and erasure

Algebraic side of Frobenius incidence. Following
Theorem gn:thm:graph, but working **dually**, in the variance of our restriction
diagrams. We capture incidence by finite families of subobjects; no choices of
leading decompositions or quotients here.

* `Balanced r V m ε`: `V` is a family of subobjects behaving like a direct sum
  decomposition (within error `ε`), measured by ranks on subsets.
* `Capped r V m`: individual lengths bounded above by weights exactly.
* `Erasure r m π E w ε`: `E` a family of subobjects ("edges") partitioned by
  `π` according to "vertex". Rank from any selection of edges is given by
  truncating the sum of edge weights `w` at each vertex by the vertex weight `m`.
* `Clears r N V`: killing `N` prevents over-counting rank on subsets.

Units: original (not normalized by volume).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable {ι κ : Type*}

structure IsRank (r : L → ℝ) : Prop where
  mono : Monotone r
  modular (x y) : r (x ⊔ y) + r (x ⊓ y) = r x + r y
  bot : r ⊥ = 0

structure Balanced [Fintype ι] (r : L → ℝ) (V : ι → L) (m : ι → ℝ) (ε : ℝ) : Prop where
  nonneg (i) : 0 ≤ m i
  total : |(∑ i, m i) - r ⊤| ≤ ε
  error (s : Finset ι) : |r (s.sup V) - ∑ i ∈ s, m i| ≤ ε

def Capped (r : L → ℝ) (V : ι → L) (m : ι → ℝ) : Prop :=
  ∀ i, r (V i) ≤ m i

open Classical in
def throughput [Fintype ι] (m : ι → ℝ) (π : κ → ι) (w : κ → ℝ)
    (s : Finset κ) : ℝ :=
  ∑ i, min (m i) (∑ e ∈ s with π e = i, w e)

def Erasure [Fintype ι] (r : L → ℝ) (m : ι → ℝ) (π : κ → ι)
    (E : κ → L) (w : κ → ℝ) (ε : ℝ) : Prop :=
  ∀ s : Finset κ, |r (s.sup E) - throughput m π w s| ≤ ε

def Clears (r : L → ℝ) (N : L) (V : ι → L) : Prop :=
  ∀ s : Finset ι, ∑ i ∈ s, (r (V i) - r (V i ⊓ N)) ≤ r (s.sup V)

/-! ## Regrouping -/

open Classical in
/-- Join over fibres. -/
def groupSup [Fintype κ] (π : κ → ι) (V : κ → L) (i : ι) : L :=
  (Finset.univ.filter (π · = i)).sup V

open Classical in
/-- Total weight on each fibre. -/
def groupSum [Fintype κ] (π : κ → ι) (w : κ → ℝ) (i : ι) : ℝ :=
  ∑ e with π e = i, w e

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
