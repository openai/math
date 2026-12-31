module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Piece
public import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Scalar profiles on a band

A stamp uses one label; `coat` is the profile assembled using an
age vector on all labels. As with `Profile.colored`, negative age
means zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open MeasureTheory.Langlands

open ArithmeticIntersections
open scoped Classical

variable {L : ℝ}

section

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G]

lemma stamp_apply (I : FBand L) (β : G) (x : ℝ) (z : TimeGroup G) :
    stamp I β x z =
      if z.1.toAdd ∈ I.region ∧ z.2 = β then max x 0 else 0 := by
  simp [stamp, Profile.colored, Profile.coe_bar, Set.indicator, FBand.region]

variable {I J : FBand L} {β γ : G} {x y : ℝ}

lemma stamp_zero_of_nonpos (hx : x ≤ 0) : stamp I β x = 0 := by
  ext z; simp [stamp_apply, hx]

lemma stamp_zero (I : FBand L) (β : G) : stamp I β 0 = 0 :=
  stamp_zero_of_nonpos le_rfl

lemma stamp_le_stamp (hI : I ≤ J) (hx : x ≤ y) : stamp I β x ≤ stamp J β y := by
  intro z
  rw [stamp_apply]
  split
  · rename_i h
    have hz := Set.Ioc_subset_Ioc hI.1 hI.2 h.1
    rw [stamp_apply, ite_eq_left ⟨hz, h.2⟩]
    exact max_le_max hx le_rfl
  · exact Profile.nonneg ..

lemma monotone_stamp (I : FBand L) (β : G) : Monotone (stamp I β) :=
  fun _ _ => stamp_le_stamp le_rfl

lemma stamp_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stamp I β (x + y) = stamp I β x + stamp I β y := by
  ext z
  simp only [stamp_apply, Profile.add_apply, max_eq_left hx, max_eq_left hy,
    max_eq_left (add_nonneg hx hy)]
  split <;> simp

lemma disjoint_stamp (h : β ≠ γ ∨ Disjoint I.region J.region) :
    Disjoint (stamp I β x) (stamp J γ y) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro z
  change min (stamp I β x z) (stamp J γ y z) ≤ 0
  rw [stamp_apply, stamp_apply]
  split
  · rename_i hx
    split
    · rename_i hy
      rcases h with h|h
      · exact (h (hx.2.symm.trans hy.2)).elim
      · exact (Set.disjoint_left.mp h hx.1 hy.1).elim
    · exact min_le_right ..
  · exact min_le_left ..

/-- Tuple of stamps on a band. -/
abbrev stamps (I : FBand L) (a : G → ℝ) (β : G) := stamp I β (a β)

/-- Scalar profile assembled from stamps. -/
def coat [Fintype G] (I : FBand L) (a : G → ℝ) : Profile G := ∑ β, stamps I a β

variable [Fintype G]

lemma coat_apply (I : FBand L) (a : G → ℝ) (z : TimeGroup G) :
    coat I a z = if z.1.toAdd ∈ I.region then max (a z.2) 0 else 0 := by
  simp [coat, stamps, Profile.sum_apply, stamp_apply, ite_and]

variable {a b : G → ℝ}

lemma coat_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coat I (a + b) = coat I a + coat I b := by
  rw [coat, coat, coat, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => stamp_add (ha β) (hb β)

lemma coat_zero (I : FBand L) : coat I (0 : G → ℝ) = 0 := by
  simp [coat, stamps, stamp_zero]

lemma coat_le_coat (hI : I ≤ J) (ha : a ≤ b) : coat I a ≤ coat J b :=
  Finset.sum_le_sum (fun β _ => stamp_le_stamp hI (ha β))

lemma coat_indicator (I : FBand L) (C : Set G) (x : ℝ) :
    coat I (C.indicator fun _ => x) = Profile.colored I.lo I.hi C x := by
  ext z
  simp [coat_apply, Profile.colored, Profile.coe_bar, FBand.region, Set.indicator, ite_and]
  split_ifs <;> simp

lemma coat_single (I : FBand L) [DecidableEq G] (β : G) (x : ℝ) :
    coat I (Pi.single β x) = stamp I β x := by
  simpa [stamp] using coat_indicator I {β} x

end

section

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

lemma stamp_mass (I : FBand L) (β : G) (x : ℝ) :
    (stamp I β x).mass = I.len / Nat.card G * max x 0 := by
  rw [stamp, Profile.mass_single, ← FBand.len, max_eq_left I.len_pos.le]

lemma stamp_moment (I : FBand L) (β : G) (x : ℝ) :
    (stamp I β x).moment = I.moment / Nat.card G * max x 0 := by
  rcases le_or_gt x 0 with hx|hx
  · rw [max_eq_right hx, stamp_zero_of_nonpos hx, Profile.moment_zero, mul_zero]
  · change ((Box.mk I x hx).bar (measurableSet_singleton β)).moment = _
    rw [Box.moment_bar, haarProb_real_singleton, max_eq_left hx.le]
    change x * I.moment * _ = _
    ring

lemma dist_stamp (I : FBand L) (β : G) (x y : ℝ) :
    dist (stamp I β x) (stamp I β y) =
      I.len / Nat.card G * |max x 0 - max y 0| := by
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm, abs_sub_comm]
    exact this _ _ (le_of_not_ge h)
  rw [dist_comm, Profile.dist_of_le (monotone_stamp I β h),
    stamp_mass, stamp_mass, ← mul_sub,
    abs_of_nonneg (sub_nonneg.mpr (max_le_max h le_rfl))]

lemma lipschitzWith_stamp (I : FBand L) (β : G) :
    LipschitzWith (Real.toNNReal (I.len / Nat.card G)) (stamp I β) := by
  have hn := div_nonneg I.len_pos.le (Nat.cast_nonneg (α := ℝ) (Nat.card G))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_stamp, Real.dist_eq, Real.coe_toNNReal _ hn]
  exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hn

lemma continuous_stamp (I : FBand L) (β : G) : Continuous (stamp I β) :=
  (lipschitzWith_stamp I β).continuous

end

section

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

lemma coat_mass (I : FBand L) (a : G → ℝ) :
    (coat I a).mass = I.len / Nat.card G * ∑ β, max (a β) 0 := by
  simp only [coat, stamps, Profile.mass_sum, stamp_mass, Finset.mul_sum]

lemma coat_moment (I : FBand L) (a : G → ℝ) :
    (coat I a).moment = I.moment / Nat.card G * ∑ β, max (a β) 0 := by
  let m : Profile G →+ ℝ := ⟨⟨Profile.moment, Profile.moment_zero⟩, Profile.moment_add⟩
  change m (coat I a) = _
  rw [coat, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => stamp_moment I β _

lemma continuous_coat (I : FBand L) : Continuous (coat (G := G) I) :=
  continuous_finsetSum _ fun β _ => (continuous_stamp I β).comp (continuous_apply β)

end

section
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G]

lemma stamp_step (I : FBand L) (β : G) (x : ℝ) : (stamp I β x).Step :=
  Profile.step_bar ..

lemma coat_step [Fintype G] (I : FBand L) (a : G → ℝ) : (coat I a).Step :=
  Profile.Step.sum fun _ _ => stamp_step ..

lemma smul_stamp_one (t : NNReal) (I : FBand L) (β : G) :
    t • stamp I β 1 = stamp I β ↑t := by
  ext z
  simp [stamp_apply]

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
