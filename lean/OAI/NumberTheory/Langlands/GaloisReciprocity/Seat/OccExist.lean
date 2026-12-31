module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Existence of occupancy

A split cut at one broad width has occupancy by Radon–Nikodym.
The occupancy remains the same at all widths for a raw read.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open Analysis.Langlands

open _root_.MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

section RN

variable {K : Sky} (F : Profile K.G)
  (m : (s : Set K.Z) → MeasurableSet s → ℝ)
  (mnn : ∀ s hs, 0 ≤ m s hs)
  (mle : ∀ s hs, m s hs ≤ (F.restrict hs).mass)
  (madd : ∀ {s t} hs ht, Disjoint s t →
    m s hs + m t ht = m (s ∪ t) (hs.union ht))

include mnn mle

private theorem m_empty : m ∅ .empty = 0 :=
  (show m ∅ .empty ≤ 0 by
    simpa only [Profile.mass_restrict, setIntegral_empty] using mle ∅ .empty).antisymm (mnn _ _)

omit mnn mle in
private theorem m_congr {s t} {hs ht} (h : s = t) : m s hs = m t ht := by subst t; rfl

include madd
private theorem sum_m {s : ℕ → Set K.Z} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (J : Finset ℕ) :
    ∑ i ∈ J, m (s i) (hs i) = m (⋃ i ∈ J, s i) (.iUnion fun i => .iUnion fun _ => hs i) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← m_empty F m mnn mle]
    exact m_congr m (by simp)
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, ih, madd]
    · exact m_congr m (by simp)
    · exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (ne_of_mem_of_not_mem hj hi).symm

private theorem hasSum_m {s : ℕ → Set K.Z} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => m (s i) (hs i)) (m _ (.iUnion hs)) := by
  have bds (J : Finset ℕ) :
      (∑ i ∈ J, m (s i) (hs i)) ≤ m _ (.iUnion hs) ∧
      m _ (.iUnion hs) - (∫ z in ⋃ i, s i, F z ∂K.κ) +
        (∑ i ∈ J, ∫ z in s i, F z ∂K.κ) ≤ ∑ i ∈ J, m (s i) (hs i) := by
    rw [sum_m F m mnn mle madd hs hd,
      ← integral_biUnion_finset J (fun i _ => hs i)
        (fun _ _ _ _ h => hd h) (fun i _ => F.integrable.integrableOn)]
    have ha : MeasurableSet (⋃ i ∈ J, s i) := .iUnion fun i => .iUnion fun _ => hs i
    have hb := MeasurableSet.iUnion hs
    have le : (⋃ i ∈ J, s i) ⊆ ⋃ i, s i :=
      iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion _ i
    have e := (madd (hb.diff ha) ha disjoint_sdiff_left).trans
      (m_congr m (ht := hb) (sdiff_union_of_subset le))
    have h := mle _ (hb.diff ha)
    rw [Profile.mass_restrict, setIntegral_sdiff ha F.integrable.integrableOn le] at h
    constructor <;> linarith [mnn _ (hb.diff ha)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun J => (bds J).2) (fun J => (bds J).1)
  let c := m _ (.iUnion hs) - (∫ z in ⋃ i, s i, F z ∂K.κ)
  simpa only [c, sub_add_cancel] using (tendsto_const_nhds (x := c)).add (hasSum_integral_iUnion hs hd F.integrable.integrableOn)

/-- Radon–Nikodym in the form needed here: nonnegative charges
dominated by profile mass have profile density. -/
theorem exists_density : ∃ f : Profile K.G, ∀ s hs, m s hs = (f.restrict hs).mass := by
  let μ := Measure.ofMeasurable (fun s hs => ENNReal.ofReal (m s hs))
    (by rw [m_empty F m mnn mle, ENNReal.ofReal_zero])
    (by
      intro s hs hd
      have h := hasSum_m F m mnn mle madd hs hd
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mnn _ _) h.summable, h.tsum_eq])
  have hμ : ∀ s hs, μ s = ENNReal.ofReal (m s hs) :=
    fun s hs => Measure.ofMeasurable_apply s hs
  have : IsFiniteMeasure μ := ⟨(hμ _ .univ).trans_lt ENNReal.ofReal_lt_top⟩
  have ac : μ ≪ K.κ := by
    intro s hs
    let t := toMeasurable K.κ s
    have ht := measurableSet_toMeasurable K.κ s
    have h := mle t ht
    rw [Profile.mass_restrict, setIntegral_measure_zero _] at h
    · exact nonpos_iff_eq_zero.mp ((measure_mono (subset_toMeasurable K.κ s)).trans
        ((hμ t ht).trans (ENNReal.ofReal_of_nonpos h)).le)
    · rwa [measure_toMeasurable]
  let D z := (μ.rnDeriv K.κ z).toReal
  have hD s hs : (∫ z in s, D z ∂K.κ) = m s hs := by
    rw [Measure.setIntegral_toReal_rnDeriv ac, measureReal_def, hμ s hs,
      ENNReal.toReal_ofReal (mnn _ _)]
  have Dle : D ≤ᵐ[K.κ] F := by
    have iD : Integrable D K.κ :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
    apply ae_le_of_forall_setIntegral_le iD F.integrable
    intro s hs _
    rw [hD s hs, ← Profile.mass_restrict _ hs]
    exact mle s hs
  let d z := min (D z) (F z)
  have dn : 0 ≤ d := fun z => le_min ENNReal.toReal_nonneg (F.nonneg z)
  have sd : IsSignal d := {
    measurable := ((μ.measurable_rnDeriv _).ennreal_toReal.min F.measurable)
    bdd := F.bdd.imp fun _ h z => le_trans
      (by rw [Real.norm_of_nonneg (dn z), F.norm_apply]; exact min_le_right _ _) (h z)
    hasCompactSupport := F.hasCompactSupport.mono fun z hz e =>
      hz (le_antisymm ((min_le_right _ _).trans_eq e) (dn z))
  }
  refine ⟨⟨d, sd, dn⟩, fun s hs => ?_⟩
  rw [← hD s hs, Profile.mass_restrict]
  exact integral_congr_ae (ae_restrict_of_ae (Dle.mono fun z hz => (min_eq_left hz).symm))

end RN

namespace Generic

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {C : R.Bundle} {F : Profile K.G} {v w : ℝ} (g : S.Generic)
include g

theorem split_density (hw : F.mass ≤ w)
    {x : S.Ecut C w} (hx : S.Split C F w x) :
    ∃ f : Profile K.G, ∀ (s : Set K.Z) (hs : MeasurableSet s),
      rk (x ⊓ S.slot C w (F.restrict hs)) = (f.restrict hs).mass := by
  let c : ℝ≥0 := ⟨C.rank, R.rank_nonneg _⟩
  have rb : rk (⊥ : S.Ecut C w) = 0 := by
    have hw' := F.mass_nonneg.trans hw
    rw [← g.slot_bot C hw', g.rk_slot C hw', Profile.mass_zero, min_eq_left hw', zero_mul]
  refine exists_density (c • F) _ (fun _ _ => rb ▸ rk_mono bot_le) ?_ ?_
  · intro s hs
    refine (rk_mono inf_le_right).trans_eq ?_
    rw [g.rk_slot' ((mass_le (restrict_le ..)).trans hw),
      restrict_smul, Profile.mass_smul]
    exact mul_comm _ _
  · intro s t hs ht hd
    have hu := hs.union ht
    have h0 := F.mass_nonneg.trans hw
    let y := x ⊓ S.slot C w (F.restrict hu)
    have hy : S.Split C F w y := g.split_inf hw hx
      (g.split_widen hw (restrict_le ..) (g.split_slot h0 _))
    have r := (Halves.iff_rank (g.slot_mask_disjoint hw hs)).mp (hy.halves hs)
    have sub (a : Set K.Z) (ha : MeasurableSet a) :
        y ⊓ S.slot C w (F.restrict ha) =
          x ⊓ S.slot C w ((F.restrict hu) ⊓ F.restrict ha) := by
      rw [g.slot_inf _ ((mass_both (restrict_le ..) (restrict_le ..)).trans hw)]
      exact inf_assoc ..
    have e : F.restrict hu ⊓ F.restrict hs = F.restrict hs := by
      ext z
      by_cases h : z ∈ s <;> simp [h]
      exact (F.restrict hu).nonneg _
    have e' : F.restrict hu ⊓ F.restrict hs.compl = F.restrict ht := by
      ext z
      by_cases h : z ∈ s
      · simp [h, disjoint_left.mp hd h]
      · by_cases k : z ∈ t <;> simp [h,k]
    rwa [sub, sub, e, e', rb, add_zero] at r

private theorem mask_const {x : S.Ink C} (hx : S.Read C F x)
    (hv : F.mass < v) (hw : F.mass < w)
    {s : Set K.Z} (hs : MeasurableSet s) :
    rk (x v ⊓ S.slot C v (F.restrict hs)) =
      rk (x w ⊓ S.slot C w (F.restrict hs)) := by
  obtain ⟨q, hq⟩ := g.usable
  wlog h : v ≤ w generalizing v w
  · exact (this hw hv (le_of_not_ge h)).symm
  rw [← hx.rad hq hv h, ← g.rad_mask hq hv.le h (hx.le_slot hw),
    g.rk_rad _ hq hv.le h (inf_le_left.trans (hx.le_slot hw))]

theorem has_occupation {x : S.Ink C} (hx : S.Read C F x) :
    S.Occupation C F x (S.occ C F x) := by
  have h : ∃ f, S.Occupation C F x f := by
    obtain ⟨v, hv⟩ := exists_gt F.mass
    obtain ⟨f, hf⟩ := g.split_density hv.le (hx.split hv)
    exact ⟨f, fun w hw s hs => (g.mask_const hx hw hv hs).trans (hf s hs)⟩
  rw [occ, dite_eq_left h]
  exact h.choose_spec

end Generic
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
