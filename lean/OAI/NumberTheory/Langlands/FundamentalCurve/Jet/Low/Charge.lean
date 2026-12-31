module

public import OAI.NumberTheory.Langlands.Profile.Edge


/-!
# Integral against steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open Filter Topology TimeGroup

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (g : TimeGroup G → ℝ)

def charge (a : Profile G) : ℝ := ∫ x, g x * a x ∂(kappa G)

theorem charge_zero : charge g 0 = 0 := by simp [charge]

variable {g} {a b f : Profile G} (hg : ContinuousOn g (tsupport f))
include hg

private theorem charge_int (ha : a ≤ f) :
    Integrable (fun x => g x * a x) (kappa G) := by
  classical
  obtain ⟨C,h⟩ := f.hasCompactSupport.exists_bound_of_continuousOn hg
  have mem x (hx : a x ≠ 0) : x ∈ tsupport f :=
    subset_tsupport _ (((a.nonneg x).lt_of_ne (Ne.symm hx)).trans_le (ha x)).ne'
  apply (a.integrable.const_mul C).mono'
  · have gm : Measurable ((tsupport f).piecewise g (fun _ => 0)) :=
      hg.measurable_piecewise continuousOn_const (isClosed_tsupport _).measurableSet
    refine (gm.aestronglyMeasurable.mul a.integrable.1).congr (Eventually.of_forall fun x => ?_)
    rw [Pi.mul_apply]
    by_cases hx : a x = 0
    · simp [hx]
    · rw [Set.piecewise_eq_of_mem _ _ _ (mem x hx)]
  · exact .of_forall fun x => by
      rw [norm_mul, Profile.norm_apply]
      by_cases hx : a x = 0
      · rw [hx, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (h x (mem x hx)) (a.nonneg x)


theorem charge_edge (D : Profile G → Prop) {z} (hz : z ∈ tsupport f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Profile.edge D z, j.2 ≤ f →
      (g z - ε) * (j.2 - j.1).mass ≤ charge g j.2 - charge g j.1 := by
  have n : ∀ᶠ x in 𝓝 z, x ∈ tsupport f → g z - ε ≤ g x :=
    eventually_nhdsWithin_iff.mp ((hg z hz).eventually (le_mem_nhds (sub_lt_self _ hε)))
  filter_upwards [Profile.edge_valid D z, Profile.edge_support D n] with j v hk hb
  have k := charge_int hg hb
  have k' := charge_int hg (v.2.2.trans hb)
  rw [Profile.mass, ← integral_const_mul, charge, charge, ← integral_sub k k']
  apply integral_mono ((j.2 - j.1).integrable.const_mul _) (k.sub k')
  intro x
  change _ ≤ g x * j.2 x - g x * j.1 x
  rw [← mul_sub]
  have e : (j.2 - j.1) x = j.2 x - j.1 x := by
    rw [Profile.sub_apply, max_eq_left (sub_nonneg.mpr (v.2.2 x))]
  rw [← e]
  by_cases d : (j.2 - j.1) x = 0
  · simp [d]
  have pos : 0 < j.2 x := by
    rw [e] at d
    exact (j.1.nonneg x).trans_lt ((v.2.2 x).lt_of_ne (Ne.symm (sub_ne_zero.mp d)))
  exact mul_le_mul_of_nonneg_right (hk d (subset_tsupport _ (pos.trans_le (hb x)).ne'))
    ((j.2 - j.1).nonneg x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
