module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Fitting

/-!
# Product of transverse intervals

 Following Estimates G10; compare Axes API in Firefly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable [Digit] [FullBand.Core] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm} [Finite I]

lemma shard_of_axes {p b i j : FullBand B t I} (a : Axes p b i j) : IntervalComplements p b i j := by
  have proj {i j x y : FullBand B t I} (a : Axes p b i j)
      (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j) :
      (x ⊔ y) ⊓ i = x := by
    rw [sup_inf_assoc_of_le _ hx.2, a.symm.cross hy.1 hy.2 a.low le_rfl, sup_eq_left.mpr hx.1]
  have vol {x y} (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j) :
      (x ⊔ y).length = x.length + y.length - p.length := by
    rw [← valuation, a.cross hx.1 hx.2 hy.1 hy.2]; abel
  have mi {x y x' y'} (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j)
      (hx' : x' ∈ Set.Icc p i) (hy' : y' ∈ Set.Icc p j) :
      (x ⊔ y) ⊓ (x' ⊔ y') = x ⊓ x' ⊔ y ⊓ y' := by
    symm
    refine eq_of_length_le (le_inf (sup_le_sup inf_le_left inf_le_left)
      (sup_le_sup inf_le_right inf_le_right)) (le_of_eq ?_)
    have e := valuation (x ⊔ y) (x' ⊔ y')
    rw [show x ⊔ y ⊔ (x' ⊔ y') = x ⊔ x' ⊔ (y ⊔ y') by ac_rfl,
      vol ⟨hx.1.trans le_sup_left,sup_le hx.2 hx'.2⟩ ⟨hy.1.trans le_sup_left,sup_le hy.2 hy'.2⟩,
      vol hx hy, vol hx' hy'] at e
    rw [vol ⟨le_inf hx.1 hx'.1,inf_le_left.trans hx.2⟩
      ⟨le_inf hy.1 hy'.1,inf_le_left.trans hy.2⟩]
    linear_combination e - valuation x x' - valuation y y'
  have one {i j x y x' : FullBand B t I} (a : Axes p b i j)
      (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j)
      (hx' : x' ∈ Set.Icc p i) (le : x ≤ x') :
      (x ⊔ y).sq (x' ⊔ y) = x.sq x' := by
    rw [show x' ⊔ y = x' ⊔ (x ⊔ y) by rw [← sup_assoc, sup_eq_left.mpr le],
      sq_opposite, inf_comm, sup_inf_assoc_of_le _ le,
      a.symm.cross hy.1 hy.2 hx'.1 hx'.2, sup_eq_left.mpr hx.1]
  have two {x y x' y'} (hx : x ∈ Set.Icc p i) (hy : y ∈ Set.Icc p j)
      (hx' : x' ∈ Set.Icc p i) (hy' : y' ∈ Set.Icc p j) (le : x ≤ x') (le' : y ≤ y') :
      (x ⊔ y).sq (x' ⊔ y') = x.sq x' + y.sq y' := by
    have cross : (x' ⊔ y) ⊓ (x ⊔ y') = x ⊔ y := by
      rw [mi hx' hy hx hy', inf_eq_right.mpr le, inf_eq_left.mpr le']
    have crown : (x' ⊔ y) ⊔ (x ⊔ y') = x' ⊔ y' := by
      rw [show x' ⊔ y ⊔ (x ⊔ y') = x' ⊔ x ⊔ (y ⊔ y') by ac_rfl,
        sup_eq_left.mpr le, sup_eq_right.mpr le']
    rw [← cross, ← crown, sq_diagonal, sq_via_inf, cross, one a hx hy hx' le,
      sup_comm x, sup_comm x, one a.symm hy hx hy' le']
  refine ⟨a.inf, a.sup, fun _ _ hx hy => proj a hx hy,
    fun x y hx hy => ?_, @vol, @mi, ?_⟩
  · rw [sup_comm]; exact proj a.symm hy hx
  intro x y x' y' hx hy hx' hy'
  have u : x ⊓ x' ∈ Set.Icc p i := ⟨le_inf hx.1 hx'.1,inf_le_left.trans hx.2⟩
  have v : y ⊓ y' ∈ Set.Icc p j := ⟨le_inf hy.1 hy'.1,inf_le_left.trans hy.2⟩
  rw [sq_via_inf, mi hx hy hx' hy', two u v hx hy inf_le_left inf_le_left,
    two u v hx' hy' inf_le_right inf_le_right, sq_via_inf x x', sq_via_inf y y',
    add_add_add_comm]

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
