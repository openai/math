module

public import OAI.NumberTheory.Langlands.Parametrix
import OAI.MeasureTheory.Langlands.RelativeIndex
import OAI.NumberTheory.Langlands.MGL.Level

/-!
# Level volume from index
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Parametrix

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL


lemma kernel {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H K : Subgroup G} (hle : H ≤ K)
    (hc : IsCompact (K : Set G)) (hk : IsOpen (K : Set G)) (ho : IsOpen (H : Set G)) :
    ∃ k : G → ℂ, Continuous k ∧ (∀ x, k x ≠ 0 → x ∈ H) ∧
      (∀ x, ‖k x‖ ≤ H.relIndex K / μ.real K) ∧ (∫ x, k x ∂μ) = 1 := by
  let C : ℝ := H.relIndex K / μ.real K
  have hp : 0 < μ.real K := ENNReal.toReal_pos
    (hk.measure_pos μ ⟨_, K.one_mem⟩).ne' hc.measure_lt_top.ne
  have hC : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) hp.le
  have hi := relIndex_ne_zero_of_open ho hc
  have hm : H.relIndex K * μ.real H = μ.real K := by
    simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal
      (relIndex_mul_measure hle ho.measurableSet hk.measurableSet hi μ)
  refine ⟨(H : Set G).indicator (fun _ => (C : ℂ)), ?_,
    fun x hx => Set.mem_of_indicator_ne_zero hx, ?_, ?_⟩
  · apply continuous_const.indicator
    rw [(show IsClopen (H : Set G) from ⟨H.isClosed_of_isOpen ho, ho⟩).frontier_eq]
    simp

  · intro x
    classical
    rw [Set.indicator_apply]
    split
    · exact (Complex.norm_of_nonneg hC).le
    · exact (norm_zero.trans_le hC)
  · rw [integral_indicator ho.measurableSet, setIntegral_const, Complex.real_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [mul_comm]
    exact (div_mul_eq_mul_div ..).trans (by rw [hm, div_self hp.ne'])

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

public lemma levelVolume
    (hi : ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ m, 0 < m →
      ((levelK n F m).relIndex (levelK n F 1) : ℝ) ≤ B * m ^ d) :
    LevelVolume n F := by
  obtain ⟨d, B, hB, h⟩ := hi
  let K := finLevel n F 1
  let μ : Measure (FinGL n F) := Measure.haar
  have hc : IsCompact (K : Set (FinGL n F)) := isCompact_finLevel ..
  have ho : IsOpen (K : Set (FinGL n F)) := isOpen_finLevel _ _ one_ne_zero
  have hp : 0 < μ.real K := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨_, K.one_mem⟩).ne' hc.measure_lt_top.ne
  refine ⟨K, d, B / μ.real K, hc, div_pos hB hp, fun m hm => ?_⟩
  have hl : finLevel n F m ≤ K := fun _ hx => levelK_le (one_dvd _) hx
  obtain ⟨k, ck, sk, bk, ek⟩ := kernel μ hl hc ho (isOpen_finLevel _ _ hm.ne')
  refine ⟨k, ck, fun x hx => ⟨hl (sk _ hx), sk _ hx⟩, fun x => (bk x).trans ?_, ek⟩
  have he : (finLevel n F m).relIndex K = (levelK n F m).relIndex (levelK n F 1) :=
    Subgroup.relIndex_subgroupOf (by apply levelK_le_finGL)
  rw [he, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h m hm) hp.le

end OAI.NumberTheory.Langlands.Parametrix
