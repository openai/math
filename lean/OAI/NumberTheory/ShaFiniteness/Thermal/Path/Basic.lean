module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Core
public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
## Tracks (finite-step flags) and sorted error
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR

/-- A bounded nonincreasing track through a lattice. -/
structure Track (L : Type*) [Lattice L] [BoundedOrder L] where
  atZ : ℝ → L
  anti : Antitone atZ
  finite : (Set.range atZ).Finite
  low : ∀ᶠ z in atBot, atZ z = ⊤
  high : ∀ᶠ z in atTop, atZ z = ⊥

namespace Track

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : CoeFun (Track L) (fun _ => ℝ → L) := ⟨atZ⟩

variable (X : Track L)

@[simps] def pair (Y : Track L) : Track (L × L) where
  atZ z := (X z, Y z)
  anti _ _ h := ⟨X.anti h, Y.anti h⟩
  finite := (X.finite.prod Y.finite).subset (by rintro _ ⟨z, rfl⟩; exact ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩)
  low := X.low.mp <| Y.low.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂
  high := X.high.mp <| Y.high.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂

lemma fiber (x) : MeasurableSet {z | X z = x} := by
  apply Set.OrdConnected.measurableSet
  exact ⟨fun _ h₁ _ h₂ _ hz => ((X.anti hz.1).trans_eq h₁).antisymm ((X.anti hz.2).trans' (ge_of_eq h₂))⟩

lemma locally {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x)) :
    LocallyIntegrable (fun z => F z (X z)) := by
  classical
  have eq : (fun z => F z (X z)) =
      (fun z => ∑ x ∈ X.finite.toFinset, {w | X w = x}.indicator (fun w => F w x) z) := by
    ext z; simp [Set.indicator]
  rw [eq]
  exact locallyIntegrable_finsetSum _ fun x _ =>
    (cont x).locallyIntegrable.indicator (X.fiber x)

lemma integrable {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x))
    (low : ∀ᶠ z in atBot, F z ⊤ = 0) (high : ∀ᶠ z in atTop, F z ⊥ = 0) :
    Integrable (fun z => F z (X z)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (X.low.and low)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (X.high.and high)
  refine ((X.locally cont).integrableOn_isCompact (isCompact_Icc (a := a) (b := b)))
    |>.integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  cases not_and_or.mp hz with
  | inl h =>
    obtain ⟨e, v⟩ := ha z (le_of_not_ge h)
    rw [e, v]
  | inr h =>
    obtain ⟨e, v⟩ := hb z (le_of_not_ge h)
    rw [e, v]

lemma cross (Y : Track L) (f : L → L → ℝ) (low : f ⊤ ⊤ = 0) (high : f ⊥ ⊥ = 0) :
    Integrable (fun z => f (X z) (Y z)) :=
  (X.pair Y).integrable (F := fun _ xy => f xy.1 xy.2) (fun _ => continuous_const)
    (Eventually.of_forall fun _ => low) (Eventually.of_forall fun _ => high)

@[simps] def later (t : ℝ) : Track L where
  atZ z := X (z+t)
  anti _ _ h := X.anti (add_le_add_left h t)
  finite := X.finite.subset (by rintro _ ⟨z,rfl⟩; exact ⟨z+t,rfl⟩)
  low := (tendsto_atBot_add_const_right _ _ tendsto_id).eventually X.low
  high := (tendsto_atTop_add_const_right _ _ tendsto_id).eventually X.high

@[simps] private def origin (L : Type*) [Lattice L] [BoundedOrder L] : Track L where
  atZ z := if z ≤ 0 then ⊤ else ⊥
  anti _ _ h := by dsimp; split_ifs <;> simp_all; order
  finite := (Set.toFinite {⊥,⊤}).subset (by rintro _ ⟨z,rfl⟩; dsimp; split <;> simp)
  low := (eventually_le_atBot 0).mono fun _ h => ite_eq_left h
  high := (eventually_gt_atTop 0).mono fun _ h => ite_eq_right (not_le.mpr h)

private lemma origin_shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v (origin L z) - v (origin L (z+t))) = t * (v ⊤ - v ⊥) := by
  have eq : (fun z => v (origin L z) - v (origin L (z+t))) =
      (Set.Ioc (-t) 0).indicator fun _ => v ⊤ - v ⊥ := by
    ext z
    simp only [origin_atZ, Set.indicator, Set.mem_Ioc]
    split_ifs <;> grind
  rw [eq, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [Real.volume_real_Ioc_of_le (neg_nonpos.mpr t0)]

lemma shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v.gap (X z) (X.later t z)) = t * (v ⊤ - v ⊥) := by
  let f := fun z => v (X z) - v (origin L z)
  have hi : Integrable f := X.cross _ (fun x y => v x - v y) (sub_self _) (sub_self _)
  have ho : Integrable fun z => v (origin L z) - v (origin L (z+t)) :=
    (origin L).cross ((origin L).later t) (fun x y => v x - v y) (sub_self _) (sub_self _)
  have eq : (fun z => v.gap (X z) (X.later t z)) =
      (fun z => (v (origin L z) - v (origin L (z+t))) + (f z - f (z+t))) := by
    ext z
    rw [later_atZ, v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))]
    unfold f; ring
  rw [eq, integral_add ho (hi.sub' (hi.comp_add_right _)), origin_shift v t0,
    integral_sub hi (hi.comp_add_right _), integral_add_right_eq_self, sub_self, add_zero]

end Track
end OAI.NumberTheory.ShaFiniteness.Thermal
