module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Contact
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.Profile.Crossing
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! Symmetry and support of profile pairings. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands Langlands

open Langlands.ArithmeticIntersections Langlands.TimeGroup _root_.MeasureTheory Set Filter

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (f g : Profile G) (z : TimeGroup G)

theorem pairing_swap : pairing f g z⁻¹ = pairing g f z := by
  rw [pairing, pairing, Profile.interaction_inv, scale, ← mul_assoc, ← Real.exp_add]
  simp only [Prod.fst_inv, toAdd_inv]
  congr 2
  ring

theorem pairing_nonneg : 0 ≤ pairing f g z :=
  mul_nonneg (Real.exp_pos _).le (Profile.interaction_nonneg ..)

theorem pairing_mono {f f' g g' : Profile G} (hf : f ≤ f') (hg : g ≤ g') :
    pairing f g ≤ pairing f' g' :=
  fun z => mul_le_mul_of_nonneg_left (Profile.interaction_mono hf hg z) (Real.exp_pos _).le

theorem pairing_sub {f f' : Profile G} (hf : f ≤ f') (g : Profile G) :
    pairing (f' - f) g = pairing f' g - pairing f g := by
  funext z
  rw [Pi.sub_apply, eq_sub_iff_add_eq]
  unfold pairing
  rw [← mul_add, ← Pi.add_apply, ← Profile.interaction_add_left, tsub_add_cancel_of_le hf]

theorem pairing_test (h : pairing f g z ≠ 0) :
    ∃ a, f a ≠ 0 ∧ g (a * z) ≠ 0 := by
  by_contra! nh
  exact h (mul_eq_zero_of_right _ (Profile.interaction_eq_zero _ _
    (Eventually.of_forall fun a => or_iff_not_imp_left.mpr (nh a))))

theorem continuous_pairing [SecondCountableTopology G] : Continuous (pairing f g) :=
  (continuous_fst.toAdd.div_const _).rexp.mul (Profile.continuous_interaction ..)

theorem integrable_pairing [T2Space G] [SecondCountableTopology G]
    {μ : Measure (TimeGroup G)} (hμ : FiniteOffOne μ)
    (hd : Disjoint (tsupport f) (tsupport g)) : Integrable (pairing f g) μ := by
  have eq : tsupport (pairing f g) = tsupport (f.interaction g) := by
    unfold tsupport
    congr 1
    ext
    simp [Function.mem_support, pairing]
  apply hμ.integrable (continuous_pairing ..)
  · rw [HasCompactSupport, eq]
    exact f.hasCompactSupport_interaction g
  · rw [eq]
    exact f.one_notMem_tsupport_interaction g hd

variable {L : ℝ} {A B : Box L}

/-- Right-shifted tests full on the overlap of phase labels. -/
theorem pairing_bar {U V : Set G} (u : MeasurableSet U) (v : MeasurableSet V)
    (hm : B.band = A.band.shift z.1.toAdd)
    (h : ∀ x ∈ U, x * z.2 ∈ V) :
    pairing (A.bar u) (B.bar v) z =
      Real.exp (z.1.toAdd / 2) *
        (A.moment * (haarProb G).real U * B.age) := by
  rw [pairing, Profile.interaction, ← Box.moment_bar _ u, Profile.moment,
    ← integral_mul_const]
  congr 2
  funext a
  rw [scale, mul_comm (Real.exp _), Box.bar_apply, Box.bar_apply]
  split
  · next ha =>
    rw [ite_eq_left]
    constructor
    · rw [hm]
      simpa [FBand.region] using ha.1
    · exact h _ ha.2
  · simp

theorem pairing_full (hm : B.band = A.band.shift z.1.toAdd) :
    pairing A.profile B.profile z = Real.exp (z.1.toAdd / 2) * (A.moment * B.age) := by
  simpa [Box.profile] using pairing_bar z .univ .univ hm (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
