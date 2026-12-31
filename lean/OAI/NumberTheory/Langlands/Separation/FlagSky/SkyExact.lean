module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkySlots
public import OAI.NumberTheory.Langlands.AF.Scales
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exact reindexed Gaussian flags (`measurements:gaussian:normal`)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open ProbabilityTheory Filter

/-- Mesoscopic input uniformly over the sequence of categories. -/
def Mesoscopic (A : ℕ → Stage) : Prop :=
  ∃ γ > 0, ∃ H c : ℝ, ∀ m > 0, ∀ t, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ j : ℕ, MesoAt (A j).C γ H c m t L ε

/-- It suffices that length rescalings be available as functors. -/
def Rescalings (A : ℕ → Stage) : Prop :=
  ∀ j : ℕ, ∀ r > 0, ∃ f : AF (A j).C (A j).C, f.Scales r

variable (A : ℕ → Stage) (V : UFrame ℕ) {I : Type} [Weather I]

/-- Exact conclusions after rank ultralimit. Label-slot object conventions:
take the copies of h indexed by slot words, with rank multiplier the
reciprocal number of copies (i.e. reciprocal total length). Thus
the length normalization **of arrays** does not need ribbons: coefficients
needn't literally be h tensored by a ribbon; if using ribbons,
the cut lattices are understood via equivalence undoing the ribbon.

Disjoint finite sets of slots: enumerate them and concatenate to give
the embedding e. Reordering does not matter. -/
structure Pure (j : (skyU I).Reindex V)
    (h : Obj (A ∘ j)) (X : ∀ n, Flag h n) : Prop where
  unit : ∀ i, len (A (j i)).C (h.E i) = 1
  law : ∀ n, (X n).law = gaussianReal 0 n
  lp : ∀ n, (X n).L2
  fixed {n} (g : ∀ k, Gate (A k).L n) :
    act (fun i => g (j i)) (X n) = X n
  reorder {n k} (p : Equiv.Perm (Fin n)) (e : Fin n ↪ Fin k) :
    up (p.toEmbedding.trans e) (X n) = up e (X n)
  disjoint (n m k : ℕ) (e : Fin (n+m) ↪ Fin k) :
    let L := up ((Fin.castAddEmb m).trans e) (X n)
    let R := up ((Fin.natAddEmb n).trans e) (X m)
    L + R = up e (X (n+m)) ∧ L.pairLaw R = L.law.prod R.law

/-- Exact Gaussian flags theorem. Stage.checks ignored. -/
def PureExists : Prop :=
  ∃ (I : Type) (_ : Weather I) (j : (skyU I).Reindex V)
    (h : Obj (A ∘ j)) (X : ∀ n, Flag h n), Pure A V j h X

end OAI.NumberTheory.Langlands.Separation.FlagSky
