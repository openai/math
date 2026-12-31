module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Call
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Closed simplex and the integral formula for calls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {z : ι → ℝ} {b : ℝ}

lemma dot_cont (z : ι → ℝ) : Continuous (z ⬝ᵥ ·) := by unfold dotProduct; fun_prop

def domain (z : ι → ℝ) (b : ℝ) := {x | 0 ≤ x ∧ z ⬝ᵥ x ≤ b}

lemma simplex_sub_domain (z : ι → ℝ) (b : ℝ) : simplex z b ⊆ domain z b :=
  fun _ h => ⟨h.1, h.2.le⟩

lemma domain_sub_simplex (z : ι → ℝ) {t} (ht : b < t) : domain z b ⊆ simplex z t :=
  fun _ h => ⟨h.1, h.2.trans_lt ht⟩

lemma domain_closed (z : ι → ℝ) (b) : IsClosed (domain z b) :=
  (isClosed_Ici (a := 0)).inter (isClosed_le (dot_cont z) continuous_const)

lemma domain_mble (z : ι → ℝ) (b) : MeasurableSet (domain z b) :=
  (domain_closed z b).measurableSet

lemma domain_compact (hz : ∀ i, 0 < z i) (b) : IsCompact (domain z b) :=
  (isCompact_Icc (a := 0) (b := fun i => (b+1) / z i)).of_isClosed_subset (domain_closed z b)
    fun _ hx => ⟨hx.1, fun i => (coord_lt_of_mem_simplex hz
      (domain_sub_simplex z (lt_add_one b) hx) i).le⟩

lemma domain_bound (hz : ∀ i, 0 < z i) (b : ℝ) (y : ι → ℝ) :
    ∃ M, ∀ x ∈ domain z b, y ⬝ᵥ x ≤ M := by
  obtain ⟨M,hM⟩ := ((domain_compact hz b).image (dot_cont y)).bddAbove
  exact ⟨M, fun _ h => hM (mem_image_of_mem _ h)⟩

lemma domain_volume (hz : ∀ i, 0 < z i) (hb : 0 < b) :
    volume (domain z b) = ENNReal.ofReal (simplexVol z b) := by
  apply le_antisymm
  · have t : Tendsto (fun t => (z,t)) (𝓝[>] b) (𝓝 (z,b)) :=
      tendsto_const_nhds.prodMk_nhds (show Tendsto (fun t => t) _ _ from nhdsWithin_le_nhds)
    have g : Tendsto (simplexVol z) _ _ := (vol_tendsto hz hb).tendsto.comp t
    apply ge_of_tendsto (ENNReal.tendsto_ofReal g)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← volume_simplex hz]
    exact measure_mono (domain_sub_simplex z hu)
  · rw [← volume_simplex hz]
    exact measure_mono (simplex_sub_domain ..)

lemma domain_real (hz : ∀ i, 0 < z i) (hb : 0 < b) :
    volume.real (domain z b) = simplexVol z b := by
  rw [measureReal_def, domain_volume hz hb, ENNReal.toReal_ofReal (simplexVol_nonneg hz b)]

lemma simplex_domain_ae (hz : ∀ i, 0 < z i) (hb : 0 < b) :
    simplex z b =ᵐ[volume] domain z b :=
  ae_eq_of_subset_of_measure_ge (simplex_sub_domain ..)
    (by rw [volume_simplex hz, domain_volume hz hb])
    (measurableSet_simplex ..).nullMeasurableSet (domain_compact hz b).measure_lt_top.ne

/-- Fit a relative neighborhood into an arbitrarily small translated domain,
even when centered on the boundary. -/
lemma domain_smaller {x} (hx : x ∈ domain z b) {t : ℝ} (ht : 0 < t) (htb : t < b) :
    ∃ l ∈ domain z (b-t), ∀ᶠ y in 𝓝 x, y ∈ domain z b → y - l ∈ domain z t := by
  have hb : 0 < b := ht.trans htb
  let u := t / b
  have hu : 0 < u := div_pos ht hb
  have hu' : 0 < 1-u := sub_pos.mpr ((div_lt_one hb).mpr htb)
  have e : u * b = t := div_mul_cancel₀ _ hb.ne'
  let l := (1-u) • x
  have h : z ⬝ᵥ l = (1-u) * (z ⬝ᵥ x) := dotProduct_smul ..
  refine ⟨l, ⟨fun i => mul_nonneg hu'.le (hx.1 i), ?_⟩, ?_⟩
  · rw [h, show b-t = (1-u) * b by linarith]
    exact mul_le_mul_of_nonneg_left hx.2 hu'.le
  have coord : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ y i → l i ≤ y i := by
    apply eventually_all.mpr
    intro i
    rcases (show 0 ≤ x i from hx.1 i).eq_or_lt with hx | hx
    · have : l i = 0 := by simp [l, ← hx]
      exact Eventually.of_forall (by simp [this])
    have : l i < x i := by change (1-u) * x i < x i; nlinarith
    filter_upwards [((continuous_apply i).tendsto x).eventually_const_le this] with y hy
    exact fun _ => hy
  have dot : ∀ᶠ y in 𝓝 x, z ⬝ᵥ y ≤ b → z ⬝ᵥ (y-l) ≤ t := by
    simp only [dotProduct_sub, h]
    rcases hx.2.eq_or_lt with hx | hx
    · rw [hx]
      exact Eventually.of_forall fun _ hy => by linarith
    have : z ⬝ᵥ x < t + (1-u) * (z ⬝ᵥ x) := by
      linarith [mul_lt_mul_of_pos_left hx hu]
    filter_upwards [((dot_cont z).tendsto x).eventually_le_const this] with y hy
    exact fun _ => sub_le_iff_le_add.mpr hy
  filter_upwards [coord,dot] with y c d
  exact fun hy => ⟨sub_nonneg.mpr (fun i => c i (hy.1 i)), d hy.2⟩

lemma call_lintegral (hz : ∀ i, 0 < z i) (hb : 0 < b) :
    (∫⁻ x in simplex z b, ENNReal.ofReal (b - z ⬝ᵥ x)) = ENNReal.ofReal (simplexCall z b) := by
  let y : Option ι → ℝ
    | none => 1
    | some i => z i
  let j := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm
  have hy : ∀ i, 0 < y i
    | none => one_pos
    | some i => hz i
  have eqv : simplexVol y b = simplexCall z b := by
    rw [simplexVol_of_pos _ hb, call_of_nonneg _ hb.le, Fintype.prod_option, Fintype.card_option]
    simp [y]
  have eqp : Measure.map j (volume.prod volume) = volume :=
    Measure.pi_map_piOptionEquivProd (fun _ => volume)
  have mem (x : ι → ℝ) (t) :
      j (x,t) ∈ simplex y b ↔ x ∈ simplex z b ∧ t ∈ Ico 0 (b - z ⬝ᵥ x) := by
    rw [mem_simplex, mem_simplex, mem_Ico]
    have : y ⬝ᵥ j (x,t) = t + z ⬝ᵥ x := by
      rw [dotProduct, Fintype.sum_option]
      change 1*t + z ⬝ᵥ x = _
      rw [one_mul]
    rw [this, lt_sub_iff_add_lt]
    constructor
    · rintro ⟨h,lt⟩
      have ht : 0 ≤ t := h none
      exact ⟨⟨fun i => h (some i), by linarith⟩, ht,lt⟩
    · rintro ⟨⟨hx,-⟩, ht,lt⟩
      refine ⟨?_,lt⟩
      rintro (_ | i)
      · exact ht
      · exact hx i
  rw [← eqv, ← volume_simplex hy, ← eqp,
    Measure.map_apply j.measurable (measurableSet_simplex ..),
    Measure.prod_apply ((measurableSet_simplex ..).preimage j.measurable),
    ← lintegral_indicator (measurableSet_simplex z b)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ simplex z b
  · rw [indicator_of_mem hx,
      show (Prod.mk x) ⁻¹' (j ⁻¹' simplex y b) = Ico 0 (b-z ⬝ᵥ x) from
        Set.ext fun t => (mem x t).trans (and_iff_right hx),
      Real.volume_Ico, sub_zero]
  · rw [indicator_of_notMem hx,
      show (Prod.mk x) ⁻¹' (j ⁻¹' simplex y b) = ∅ from
        eq_empty_of_forall_notMem fun t h => hx ((mem x t).mp h).1, measure_empty]

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
