module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore

/-!
# Analytic input for the Hoffman argument

The two-letter alphabet here indexes the two forms `dt/t` (false) and
`dt/(t-1)` (true). Words in iterated integrals run in **reverse**
chronological order. (They should not be confused with the other use of
Bool, in *indices* for the Hoffman family.)

`IsKZ` collects the properties of KZ endpoint integrals used here;
`Realization` links them to multiple zeta values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Filter Topology

/-- The regularized limit at 1 (from the left). -/
def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)

/-- Properties of the single-variable family used to identify KZ values. -/
structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)

def dual (w : List Bool) : List Bool := w.reverse.map Bool.not

/-- Properties used of the analytic associator. -/
structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F

/-- Symbol of an index (entries are positive). -/
def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])

/-- Assembly node: coefficient formula. -/
def Realization : Prop :=
  ∀ A, IsKZ A → ∀ s, Admissible s →
    A (code s) = (-1) ^ s.length * (mzv s : ℂ)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
