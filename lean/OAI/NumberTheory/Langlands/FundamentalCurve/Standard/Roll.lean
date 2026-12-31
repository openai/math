module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Averaging phase cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open MeasureTheory Set

variable {X G : Type} [TopologicalSpace X] [CompactSpace X]
  [Group G] [TopologicalSpace G] [CompactSpace G]

/-- Steps selected by a cell, up to its boundary. -/
structure CellStep (π : C(X,G)) (U : Set G) (c : Steps X) : Prop where
  choice (x) : (c.val x = 1 ∧ π x ∈ closure U) ∨
                (c.val x = 0 ∧ π x ∈ closure Uᶜ)

/-- A rotation-invariance criterion on functionals of steps. -/
structure Roll (π : C(X,G)) (φ : Steps X →L[ℂ] ℂ) : Prop where
  through (f : C(G,ℂ)) : f.comp π ∈ Steps X
  one : φ 1 = 0
  turn (g : G) : ∃ r : C(X,X), (∀ x, π (r x) = π x * g) ∧ ∀ c, φ (Steps.map r c) = φ c

namespace Roll

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

section Average
variable {E : Type} [NormedAddCommGroup E]

private def shift (f : C(G,E)) (g : G) : C(G,E) :=
  ⟨fun y => f (y*g), by fun_prop⟩

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
private theorem ct (f : C(G,E)) : Continuous (shift f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : G × G => f (x.2*x.1))
  fun_prop

variable [NormedSpace ℝ E] [CompleteSpace E]

private theorem mean (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (f : C(G,E)) {S : Set C(G,E)} (cv : Convex ℝ S) (cl : IsClosed S)
    (h : ∀ g, shift f g ∈ S) :
    ContinuousMap.const _ (∫ g, f g ∂μ) ∈ S := by
  have i : Integrable (shift f) μ := (ct f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have : ∫ g, shift f g ∂μ = ContinuousMap.const _ (∫ g, f g ∂μ) := by
    refine ContinuousMap.ext fun y => ?_
    rw [ContinuousMap.integral_apply i]
    exact integral_mul_left_eq_self f _
  rw [← this]
  exact cv.integral_mem cl (Filter.Eventually.of_forall h) i

end Average

variable {π : C(X,G)} {φ : Steps X →L[ℂ] ℂ}

section Through

variable (r : Roll π φ)

def back : C(G,ℂ) →L[ℂ] Steps X where
  toFun f := ⟨_, r.through f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.continuous_precomp π).subtype_mk _

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
include μ
private theorem null_back (f) : φ (r.back f) = 0 := by
  let S := {w | φ (r.back w) = φ (r.back f)}
  have h : ContinuousMap.const _ (∫ g, f g ∂μ) ∈ S := by
    refine mean μ f ?_ (isClosed_eq (by fun_prop) continuous_const) ?_
    · intro x hx y hy a b _ _ e
      change φ (r.back (a • x + b • y)) = _
      rw [map_add,map_add,ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower,hx,hy, ← add_smul,e,one_smul]
    · intro g
      obtain ⟨t, ht, j⟩ := r.turn g
      refine Eq.trans ?_ (j (r.back f))
      congr 1
      exact Subtype.ext (ContinuousMap.ext fun x => congrArg f (ht x).symm)
  have e (z) : r.back (ContinuousMap.const _ z) = z • (1 : Steps X) :=
    Subtype.ext (ContinuousMap.ext fun _ => (mul_one z).symm)
  rw [← h, e, map_smul, r.one, smul_zero]

include r in
/-- A bound with the integral (rather than supremum) of a majorant. -/
private theorem average_bound (c : Steps X) (m : C(G,ℝ)) (p : ∀ y, 0 ≤ m y)
    (h : ∀ x, ‖c.val x‖ ≤ m (π x)) :
    ‖φ c‖ ≤ ‖φ‖ * ∫ y, m y ∂μ := by
  let S := {f : C(G,ℝ) | ∃ d : Steps X, φ d = φ c ∧ ∀ x, ‖d.val x‖ ≤ f (π x)}
  have cv : Convex ℝ S := by
    rintro f ⟨d,eq,b⟩ g ⟨e,eq',b'⟩ a r ha hr ar
    refine ⟨a • d + r • e, ?_, fun x => ?_⟩
    · rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
        eq, eq', ← add_smul, ar, one_smul]
    · apply (norm_add_le (a • d.val x) (r • e.val x)).trans
      rw [norm_smul,norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (b x) ha) (mul_le_mul_of_nonneg_left (b' x) hr)
  have bd : S ⊆ {f | ‖φ c‖ ≤ ‖φ‖ * ‖f‖} := by
    rintro f ⟨d,eq,b⟩
    refine (congrArg _ eq.symm).le.trans ((φ.le_opNorm d).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
      (b x).trans ((le_abs_self _).trans (f.norm_coe_le_norm _))
  suffices ContinuousMap.const G (∫ y, m y ∂μ) ∈ closure S by
    have k := closure_minimal bd (isClosed_le continuous_const (by fun_prop)) this
    have hp : 0 ≤ ∫ y, m y ∂μ := integral_nonneg p
    refine le_trans (show ‖φ c‖ ≤ ‖φ‖ * ‖ContinuousMap.const G (∫ y, m y ∂μ)‖ from k)
      (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hp).mpr ?_) (norm_nonneg φ))
    intro y; simp [abs_of_nonneg hp]
  refine mean μ m cv.closure isClosed_closure fun g => subset_closure ?_
  obtain ⟨t,j,e⟩ := r.turn g
  exact ⟨_,e c, fun x => (h (t x)).trans_eq (congrArg m (j x))⟩

open Filter Topology

variable [T2Space G] [μ.OuterRegular]

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
private theorem collar (F : Set G) (hf : IsClosed F) (hz : μ F = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : C(G,ℝ), (∀ x, 0 ≤ m x) ∧ (∀ x ∈ F, m x = 1) ∧ ∫ x, m x ∂μ ≤ ε := by
  obtain ⟨O,fo,o,i⟩ := F.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (μ := μ) (by rw [hz]; positivity)
  obtain ⟨m,j,u,b⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl hf
    (disjoint_left.mpr fun x t r => t (fo r))
  refine ⟨m,fun x => (b x).1,fun x h => u h,?_⟩
  have e : μ.real O ≤ ε := by
    simpa [measureReal_def, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top i.le
  rw [← integral_indicator_one o.measurableSet] at e
  refine (integral_mono
    (m.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator o.measurableSet) ?_).trans e
  intro x
  by_cases h : x ∈ O
  · rw [indicator_of_mem h]; exact (b x).2
  · rw [indicator_of_notMem h]; exact (j h).le

/-- Averaged functional also sees zero on cells times continuous coefficients. -/
theorem null_cell {U : Set G} {c : Steps X} (u : CellStep π U c)
    (hz : μ (frontier U) = 0) (f : C(G,ℂ)) :
    φ (r.back f * c) = 0 := by
  classical
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have t : Tendsto (fun ε => ‖φ‖ * (‖f‖ * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (t.const_mul ‖f‖).const_mul ‖φ‖
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change _ ≤ ‖φ‖ * (‖f‖ * ε)
  obtain ⟨m,p,h,i⟩ := collar μ _ isClosed_frontier hz ε hε
  let g : C(G,ℂ) := ⟨fun y => if y ∈ U then f y * (1 - m y) else 0, by
    refine Continuous.if (fun y t => ?_) (by fun_prop) continuous_const
    simp [h y t]⟩
  have on (y) (a : y ∈ closure U) : g y = f y * (1 - m y) := by
    by_cases q : y ∈ U
    · exact ite_eq_left q
    have : y ∈ frontier U := by
      rw [frontier_eq_closure_inter_closure]; exact ⟨a,subset_closure q⟩
    simp [g,q,h y this]
  have off (y) (a : y ∈ closure Uᶜ) : g y = 0 := by
    by_cases q : y ∈ U
    · have : y ∈ frontier U := by
        rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure q,a⟩
      simp [g,q,h y this]
    exact ite_eq_right q
  rw [← sub_zero (φ _), ← r.null_back μ g, ← map_sub]
  have pos (y) : 0 ≤ ‖f‖ * m y := mul_nonneg (norm_nonneg _) (p _)
  refine (r.average_bound μ _ ⟨fun y => ‖f‖ * m y, by fun_prop⟩ pos ?_).trans ?_
  · intro x
    change ‖f (π x) * c.val x - g (π x)‖ ≤ ‖f‖ * m (π x)
    rcases u.choice x with ⟨j,a⟩ | ⟨j,a⟩
    · rw [j,on _ a,mul_sub,sub_sub_cancel,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (p _)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (p _)
    · rw [j,off _ a,mul_zero,sub_zero,norm_zero]; exact pos _
  · change ‖φ‖ * (∫ y, ‖f‖ * m y ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i (norm_nonneg _)) (norm_nonneg φ)

end Through
end Roll
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
