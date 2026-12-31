module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Rectangle algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Set TimeGroup

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
variable {L : ℝ} (I : Box L)

open scoped Classical in
theorem bar_value {E : Set G} (h : MeasurableSet E) (z : TimeGroup G) :
    I.bar h z = if z.2 ∈ E then I.profile z else 0 := by
  split
  case isTrue m =>
    change _ = I.bar .univ z
    by_cases hz : z.1.toAdd ∈ I.band.region
    · rw [I.bar_mem (z := z) h ⟨hz,m⟩, I.bar_mem (z := z) .univ ⟨hz,trivial⟩]
    · rw [I.bar_notMem (z := z) h (mt And.left hz),
        I.bar_notMem (z := z) .univ (mt And.left hz)]
  case isFalse m =>
    exact I.bar_notMem h (mt And.right m)

theorem bar_dual {E H : Set G} (e : MeasurableSet E) (h : MeasurableSet H) :
    I.bar (e.inter h).compl = I.bar e.compl ⊔ I.bar h.compl := by
  ext z
  rw [Profile.sup_apply, bar_value, bar_value, bar_value]
  by_cases a : z.2 ∈ E <;> by_cases b : z.2 ∈ H <;>
    simp [a,b]

theorem bar_clip {J : Box L} (le : J ≤ I) {E : Set G} (e : MeasurableSet E) :
    J.bar e = I.bar e ⊓ J.profile := by
  ext z
  rw [Profile.inf_apply, bar_value, bar_value]
  split
  · exact (min_eq_right (Box.profile_mono le z)).symm
  · exact (min_eq_left (J.profile.nonneg z)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
