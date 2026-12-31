module

public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.MaxUnram
import OAI.NumberTheory.Langlands.TeichmullerRepresentatives
import OAI.NumberTheory.Langlands.InertiaAction

/-!
# Tame radicals and unramified extensions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing IntermediateField

lemma integers.eq_of_pow {L : Type} [NormedField L] [IsUltrametricDist L]
    {x y : integers L} {n : ℕ} (hn : (n : resField L) ≠ 0) (hy : ‖(y:L)‖ = 1)
    (h : residue _ x = residue _ y) (he : x^n = y^n) : x = y := by
  have hz : residue _ y ≠ 0 := by
    rw [Ne,residue_eq_zero_iff,integers.mem_maximalIdeal,hy]
    exact lt_irrefl _
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hgne : residue _ g ≠ 0 := by
    rw [RingHom.map_geom_sum₂, h, geom_sum₂_self]
    exact mul_ne_zero hn (pow_ne_zero _ hz)
  have hg : g ≠ 0 := fun h0 ↦ hgne (by rw [h0, map_zero])
  apply sub_eq_zero.mp
  suffices g * (x - y) = 0 from (mul_eq_zero.mp this).resolve_left hg
  rw [geom_sum₂_mul, he, sub_self]

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {K}

lemma mem_maxUnram_of_pow {x : AlgClosure K} (hx : ‖x‖ = 1)
    {n : ℕ} (hn : ¬ (resChar K).val ∣ n) (h : x^n ∈ maxUnram K) :
    x ∈ maxUnram K := by
  rw [maxUnram,mem_fixedField_iff] at h ⊢
  intro σ hσ
  let Y : integers (AlgClosure K) := ⟨x,hx.le⟩
  let X := integers.gal K (AlgClosure K) σ Y
  have e : (X : AlgClosure K) = σ x := integers.coe_gal ..
  rw [← e]
  suffices X = Y from congrArg Subtype.val this
  apply integers.eq_of_pow (n := n) _ hx
  · rw [integers.residue_eq, dist_eq_norm_sub,e]
    exact (AbsGal.mem_inertia_iff ..).mp hσ Y
  · apply Subtype.ext
    change (X : AlgClosure K)^n = x^n
    rw [e, ← map_pow, h σ hσ]
  · rw [← map_natCast (algebraMap (resField K) (resField (AlgClosure K))), map_ne_zero,
      Ne, CharP.cast_eq_zero_iff _ (resChar K).val]
    exact hn

lemma mem_maxUnram_iff_norm {x : AlgClosure K} {n : ℕ} (hn : ¬ (resChar K).val ∣ n)
    (h : x^n ∈ maxUnram K) : x ∈ maxUnram K ↔ ∃ y : K, ‖x‖ = ‖y‖ := by
  refine ⟨exists_norm_eq_maxUnram, ?_⟩
  rintro ⟨y,hy⟩
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  let z := algebraMap K (AlgClosure K) y
  have he : ‖z‖ = ‖x‖ := by rw [norm_algebraMap',hy]
  have hz : z ≠ 0 := by rwa [← norm_ne_zero_iff,he,norm_ne_zero_iff]
  have hm : z ∈ maxUnram K := (maxUnram K).algebraMap_mem y
  rw [← div_mul_cancel₀ x hz]
  refine mul_mem (mem_maxUnram_of_pow ?_ hn ?_) hm
  · rw [norm_div,he,div_self (norm_ne_zero_iff.mpr hx)]
  · rw [div_pow]
    exact div_mem h (pow_mem hm n)

theorem mem_maxUnram_iff_dvd_ord {x : AlgClosure K} {n : ℕ} (hn : ¬ (resChar K).val ∣ n)
    {a : K} (h : x^n = algebraMap K (AlgClosure K) a) :
    x ∈ maxUnram K ↔ (n:ℤ) ∣ ordInt a := by
  have hne : n ≠ 0 := fun e ↦ hn (e.symm ▸ dvd_zero _)
  rw [mem_maxUnram_iff_norm hn (by rw [h]; exact (maxUnram K).algebraMap_mem a)]
  by_cases ha : a = 0
  · subst a
    rw [map_zero, pow_eq_zero_iff hne] at h
    exact iff_of_true ⟨0,by simp [h]⟩ (by simp)
  have hp : ‖x‖^n = ‖a‖ := by rw [← norm_pow,h,norm_algebraMap']
  have cmp (y : K) : ‖x‖ = ‖y‖ ↔ (ordInt a : WithTop ℤ) = n • ord K y := by
    rw [coe_ordInt ha, ← AddValuation.map_pow,ord_eq_ord,norm_pow,← hp]
    exact (pow_left_strictMonoOn₀ hne).injOn.eq_iff (norm_nonneg _) (norm_nonneg _) |>.symm
  simp_rw [cmp]
  constructor
  · rintro ⟨y,e⟩
    have hy : y ≠ 0 := by
      intro hz
      rw [← AddValuation.map_pow,hz,zero_pow hne,AddValuation.map_zero] at e
      exact WithTop.coe_ne_top e
    rw [← coe_ordInt hy, ← WithTop.coe_nsmul, WithTop.coe_eq_coe,nsmul_eq_mul] at e
    exact ⟨_,e⟩
  · rintro ⟨m,e⟩
    refine ⟨(uniformizer K : K)^m,?_⟩
    rw [(isUnif_uniformizer K).ord_zpow, ← WithTop.coe_nsmul,nsmul_eq_mul,e]

end OAI.NumberTheory.Langlands
