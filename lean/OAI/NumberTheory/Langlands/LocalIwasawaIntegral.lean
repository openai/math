module

public import OAI.NumberTheory.Langlands.UAK
public import OAI.NumberTheory.Langlands.MatrixGroupScale
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
public import OAI.Topology.Langlands.SubgroupSecondCountable

import OAI.NumberTheory.Langlands.ParabolicHaar
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.Blocks.UnipotentK

/-!
# Iwasawa integration on local GL

Applies the abstract formula to either diagonal or block coordinates.
We provide both the weighted formula (including quotient variant) and the
measure-preserving formula with the diagonal on the left.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

namespace IsUAK

variable {U A K G : Type*} [Group U] [Group G]
  [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace G]
  [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace K] [MeasurableSpace G]

variable {i : U →* G} {j : A → G} {k : K → G} {δ : A → ℝ}
  {du : Measure U} {da : Measure A} {dk : Measure K} {dg : Measure G} {c : ℝ}
  (H : IsUAK i j k δ du da dk dg c)

include H

lemma preserving_auk [BorelSpace U] [BorelSpace A] [BorelSpace K] [BorelSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [SFinite du] [SFinite da]
    {act : A → U → U}
    (hj : ∀ a, HasJacobian du du (act a) (δ a))
    (hr : ∀ a u, j a * i u = i (act a u) * j a) :
    MeasurePreserving (fun p ↦ j p.2.1 * i p.2.2 * k p.1)
      (c.toNNReal • dk.prod (da.prod du)) dg := by
  let r (p : K × A × U) := j p.2.1 * i p.2.2 * k p.1
  have hm : Measurable r :=
    ((H.continuous_j.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (H.emb.continuous.measurable.comp (measurable_snd.comp measurable_snd))).mul
      (H.continuous_k.measurable.comp measurable_fst)
  refine ⟨hm, ?_⟩
  ext s hs
  have hf : Measurable (s.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    H.lintegral hf, lintegral_map hf hm, lintegral_smul_measure, lintegral_prod]
  swap
  · exact (hf.comp hm).aemeasurable
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal]
  refine congrArg (_ * ·) (lintegral_congr fun x ↦ ?_)
  rw [lintegral_prod]
  swap
  · exact ((hf.comp hm).comp measurable_prodMk_left).aemeasurable
  refine lintegral_congr fun a ↦ ?_
  rw [← (hj a).lintegral]
  exact lintegral_congr fun u ↦ by simp only [r, hr]

lemma factor_one [IsProbabilityMeasure dk] {S : Set G} {T : Set A} {V : Set U}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hV : MeasurableSet V)
    (hg : dg S = 1) (ha : da T = 1) (hu : du V = 1)
    (hd : ∀ a ∈ T, δ a = 1)
    (hm : ∀ u a x, i u * j a * k x ∈ S ↔ u ∈ V ∧ a ∈ T) :
    c = 1 := by
  rw [← lintegral_indicator_one hS, H.lintegral (measurable_one.indicator hS)] at hg
  have hi (a x) :
      ENNReal.ofReal (δ a)⁻¹ *
        (∫⁻ u, S.indicator 1 (i u * j a * k x) ∂du) =
        T.indicator 1 a := by
    by_cases h : a ∈ T
    · rw [hd a h, inv_one, ENNReal.ofReal_one, one_mul, Set.indicator_of_mem h,
        Pi.one_apply, ← hu, ← lintegral_indicator_one hV]
      refine lintegral_congr fun u ↦ ?_
      by_cases huv : u ∈ V
      · rw [Set.indicator_of_mem ((hm u a x).mpr ⟨huv, h⟩), Set.indicator_of_mem huv]; rfl
      · rw [Set.indicator_of_notMem (fun hu ↦ huv ((hm u a x).mp hu).1), Set.indicator_of_notMem huv]
    · simp [Set.indicator, hm, h]
  simp_rw [hi, lintegral_indicator_one hT, ha, lintegral_const,
    measure_univ, one_mul, mul_one] at hg
  exact ENNReal.ofReal_eq_one.mp hg

end IsUAK

section ring

open MGL

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [UnitVol R] [IsUnitVol R] [CharactersDetermined R]
  {K : Subgroup (MGL n R)} [CompactSpace K]

theorem MGL.exists_borel_uak_of_split
    (hs : ∀ g, ∃ (b : borel n R) (k : K), g = b.val * k.val)
    (du : Measure (unip n R)) (da : Measure (Fin n → Rˣ))
    (dk : Measure K) (dg : Measure (MGL n R))
    [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg] :
    ∃ c, IsUAK (unip n R).subtype diag Subtype.val borelDelta du da dk dg c :=
  (borelSD n R).exists_isUAK_compact (i := (borel n R).subtype) (k := K.subtype)
    isClosed_borel.isClosedEmbedding_subtypeVal continuous_subtype_val hs
    continuous_borelDelta (jacobian_unipConj_diag du) da dk dg

theorem Blocks.exists_uak_of_split {ι : Type} [Fintype ι] [LinearOrder ι]
    (s : Blocks n ι) (hs : ∀ g, ∃ (p : s.parabolic R) (k : K), g = p.val * k.val)
    (du : Measure (s.unipotent R)) (da : Measure (∀ i, MGL (s.size i) R))
    (dk : Measure K) (dg : Measure (MGL n R))
    [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg] :
    ∃ c, IsUAK (s.unipotent R).subtype s.block Subtype.val s.delta du da dk dg c :=
  s.parabolicSD.exists_isUAK_compact (i := (s.parabolic R).subtype) (k := K.subtype)
    s.isClosed_parabolic.isClosedEmbedding_subtypeVal continuous_subtype_val hs
    s.continuous_delta (s.jacobian_unipotentConj_block du) da dk dg

end ring

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

namespace MGL

variable (du : Measure (unip n K)) (da : Measure (Fin n → Kˣ))
  (dk : Measure (maxK n K)) (dg : Measure (MGL n K))
  [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg]

theorem exists_borel_uak :
    ∃ c, IsUAK (unip n K).subtype diag Subtype.val borelDelta du da dk dg c :=
  exists_borel_uak_of_split iwasawa_borel du da dk dg

theorem exists_borel_auk :
    ∃ c : ℝ, 0 < c ∧ MeasurePreserving (fun p ↦ diag p.2.1 * p.2.2.val * p.1.val)
      (c.toNNReal • dk.prod (da.prod du)) dg := by
  obtain ⟨c, h⟩ := exists_borel_uak du da dk dg
  exact ⟨c, h.pos_c, h.preserving_auk (jacobian_unipConj_diag du)
    (fun a u ↦ congrArg Subtype.val ((borelSD n K).rel a u))⟩

end MGL

namespace Blocks

open MGL

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (du : Measure (s.unipotent K)) (da : Measure (∀ i, MGL (s.size i) K))
  (dk : Measure (maxK n K)) (dg : Measure (MGL n K))
  [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsHaarMeasure dg]

theorem exists_uak :
    ∃ c, IsUAK (s.unipotent K).subtype s.block Subtype.val s.delta du da dk dg c :=
  s.exists_uak_of_split s.iwasawa du da dk dg

theorem exists_auk :
    ∃ c : ℝ, 0 < c ∧ MeasurePreserving (fun p ↦ s.block p.2.1 * p.2.2.val * p.1.val)
      (c.toNNReal • dk.prod (da.prod du)) dg := by
  obtain ⟨c, h⟩ := s.exists_uak du da dk dg
  exact ⟨c, h.pos_c, h.preserving_auk (s.jacobian_unipotentConj_block du)
    (fun a u ↦ congrArg Subtype.val (s.parabolicSD.rel a u))⟩

end Blocks

/-! ## Exact normalization in the ultrametric case -/

variable [IsUltrametricDist K]

namespace Blocks

open MGL

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  (dx : Measure K) [IsAddHaarMeasure dx]

lemma unipotentHaar_maxK :
    s.unipotentHaar dx {u | u.val ∈ maxK n K} =
      dx (integers K) ^ Fintype.card s.Upper := by
  have e : {u : s.unipotent K | u.val ∈ maxK n K} =
      s.unipotentEquiv ⁻¹' Set.univ.pi (fun _ ↦ (integers K : Set K)) := by
    ext u
    simp only [Set.mem_ofPred, s.unipotent_mem_maxK u.prop, Set.mem_preimage,
      Set.mem_univ_pi]
    exact ⟨fun h p ↦ h _ _ p.prop, fun h i j hij ↦ h ⟨(i, j), hij⟩⟩
  rw [e, (s.measurePreserving_unipotentEquiv dx).measure_preimage,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  exact (isCompact_univ_pi fun _ ↦ integers.isCompact K).measurableSet.nullMeasurableSet

lemma local_uak (hx : dx (integers K) = 1)
    (dk : Measure (maxK n K)) [IsHaarMeasure dk] [IsProbabilityMeasure dk] :
    IsUAK (s.unipotent K).subtype s.block Subtype.val s.delta (s.unipotentHaar dx)
      (Measure.pi fun i ↦ localHaar (s.size i) K) dk (localHaar n K) 1 := by
  have : IsHaarMeasure (Measure.pi fun i ↦ localHaar (s.size i) K) := pi.isHaarMeasure _
  obtain ⟨c, h⟩ := s.exists_uak (s.unipotentHaar dx)
    (Measure.pi fun i ↦ localHaar (s.size i) K) dk (localHaar n K)
  suffices c = 1 by rwa [← this]
  have hm := (isCompact_maxK n K).measurableSet
  have ha := (isCompact_univ_pi fun i ↦ isCompact_maxK (s.size i) K).measurableSet
  have hu : MeasurableSet {u : s.unipotent K | u.val ∈ maxK n K} :=
    hm.preimage measurable_subtype_coe
  refine h.factor_one hm ha hu (localHaar_maxK ..) ?_ ?_
    (fun a ha' ↦ s.delta_of_mem_maxK (Set.mem_univ_pi.mp ha')) ?_
  · simp [pi_pi, localHaar_maxK]
  · rw [unipotentHaar_maxK, hx, one_pow]
  · intro u a k
    change u.val * s.block a * k.val ∈ maxK n K ↔ _
    rw [(maxK n K).mul_mem_cancel_right k.prop, s.mul_block_mem_maxK u.prop, Set.mem_univ_pi]
    rfl

end Blocks

namespace MGL

lemma borel_uak_local
    (du : Measure (unip n K)) (da : Measure (Fin n → Kˣ)) (dk : Measure (maxK n K))
    [IsHaarMeasure du] [IsHaarMeasure da] [IsHaarMeasure dk] [IsProbabilityMeasure dk]
    (hu : du {u | u.val ∈ maxK n K} = 1)
    (ha : da {a | ∀ i, ‖(a i : K)‖ = 1} = 1) :
    IsUAK (unip n K).subtype diag Subtype.val borelDelta du da dk (localHaar n K) 1 := by
  obtain ⟨c, h⟩ := exists_borel_uak du da dk (localHaar n K)
  suffices c = 1 by rwa [← this]
  have hm := (isCompact_maxK n K).measurableSet
  refine h.factor_one hm ?_ ?_ (localHaar_maxK ..) ha hu ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (Units.continuous_val.comp (continuous_apply i)).norm.measurable measurable_const
  · exact hm.preimage measurable_subtype_coe
  · intro a ha'
    change ∀ i, ‖(a i : K)‖ = 1 at ha'
    simp [borelDelta_apply, uvol_eq_modulus, coe_modulus, ha']
  · intro u a k
    change u.val * diag a * k.val ∈ maxK n K ↔ _
    rw [(maxK n K).mul_mem_cancel_right k.prop, mul_diag_mem_maxK u.prop]
    rfl

end MGL

end OAI.NumberTheory.Langlands
