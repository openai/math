module

public import OAI.NumberTheory.Langlands.MGL.HaarDefs
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.LieTheory.Langlands.Itr
public import OAI.LieTheory.Langlands.Ops
public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.LieTheory.Langlands.FiniteDM
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.LieTheory.Langlands.DMVector
import OAI.Topology.Langlands.SubgroupSecondCountable

/-!
# A finite kernel identity with polynomial level cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter _root_.Topology
open MGL

private theorem prodHaar_aux
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] [LocallyCompactSpace A]
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K]
    (e : G ≃ₜ* A × K) :
    ((Measure.haar.prod Measure.haar).map e.symm).IsHaarMeasure ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (f : G → E) (F : A → E) (k : K → ℂ),
      (∫ y, k y ∂Measure.haar) = 1 →
      (∀ x y, f (e.symm (x,y)) = k y • F x) →
      ∫ g, f g ∂(Measure.haar.prod Measure.haar).map e.symm = ∫ x, F x ∂Measure.haar := by
  refine ⟨by infer_instance, ?_⟩
  intro E _ _ _ f F k hk h
  have he : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  rw [he.integral_map, ← integral_prod_swap, ← one_smul ℂ (∫ x, F x ∂Measure.haar),
      ← hk, ← integral_prod_smul]
  exact integral_congr_ae (Eventually.of_forall fun z => h z.2 z.1)

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F
local notation "K" => FinGL n F

namespace Parametrix

open LieTheory.Langlands

variable (n F)

def prodMeasure : Measure G :=
  (Measure.haar.prod Measure.haar).map (adelProdEquiv n F).symm

instance : (prodMeasure n F).IsHaarMeasure := by
  exact (prodHaar_aux (adelProdEquiv n F)).1

/-- There are probability-density-type kernels supported on finite levels
whose sup norms grow polynomially. -/
def LevelVolume : Prop :=
  ∃ (t : Set K) (d : ℕ) (C : ℝ), IsCompact t ∧ 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∃ k : K → ℂ, Continuous k ∧
      (∀ x, k x ≠ 0 → x ∈ t ∧ x.val ∈ levelK n F m) ∧
      (∀ x, ‖k x‖ ≤ C * m ^ d) ∧ (∫ x, k x ∂Measure.haar) = 1

variable {n F}

lemma tensor (a : A → ℂ) (k : K → ℂ)
    (h : (∫ x, k x ∂Measure.haar) = 1) (π : HilbRep G)
    (v : π) (hv : ∀ x, k x ≠ 0 → π.ρ x.val v = v) :
    ∫ g, (a (arch g) * k (finite g)) • π.ρ g v ∂prodMeasure n F =
      ∫ x, a x • π.ρ (ofArch x) v ∂Measure.haar := by
  let e := adelProdEquiv n F
  refine (prodHaar_aux e).2 π _ _ k h (fun x y => ?_)
  change (a (e (e.symm (x,y))).1 * k (e (e.symm (x,y))).2) •
    π.ρ (ofArch x * y.val) v = _
  rw [e.apply_symm_apply]
  dsimp only
  by_cases hy : k y = 0
  · rw [hy, mul_zero, zero_smul, zero_smul]
  rw [mul_comm, mul_smul, map_mul, mul_apply_eq_comp, hv y hy]

theorem decomposeFor [FiniteDM.{0}] (h : LevelVolume n F) (π : HilbRep G) :
    ∃ (r d : ℕ) (s : Set G) (C : ℝ), IsCompact s ∧ 0 < C ∧
      ∀ (m : ℕ), 0 < m → ∀ v ∈ π.aLevel m,
        ∃ (w : Fin r → π) (k : Fin r → G → ℂ),
          π.aVal v = ∑ i, (∫ g, k i g • π.ρ g (w i) ∂prodMeasure n F) ∧
          ∀ i, Continuous (k i) ∧ Function.support (k i) ⊆ s ∧
            (∀ g, ‖k i g‖ ≤ C * m ^ d) ∧ ‖w i‖ ≤ C * π.aSemi d v := by
  obtain ⟨t, D, C, ht, hC, hk⟩ := h
  obtain ⟨u, hu, hu1⟩ := exists_compact_mem_nhds (1 : A)
  obtain ⟨r, a, xs, ha, he⟩ := FiniteDM.expand_smooth Measure.haar π.arch 0 hu1
  choose B hB using fun i => (ha i).2.1.exists_bound_of_continuous (ha i).1.continuous
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (xs i).length).bddAbove
  obtain ⟨M, hM⟩ := (Set.finite_range fun i =>
    max (B i * C) ((xs i).map norm).prod).bddAbove
  refine ⟨r, max d D, (adelProdEquiv n F) ⁻¹' (u ×ˢ t), max M 1,
    (adelProdEquiv n F).toHomeomorph.isCompact_preimage.mpr (hu.prod ht),
    lt_of_lt_of_le zero_lt_one (le_max_right ..), fun m hm v hv => ?_⟩
  obtain ⟨k, hc, hs, hb, hi⟩ := hk m hm
  let w i := π.aVal (π.adρs (xs i) v)
  refine ⟨w, fun i g => a i (arch g) * k (finite g), ?_, fun i => ?_⟩
  · refine (he v.val).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (tensor _ _ hi π (w i) (fun x hx =>
      π.mem_aLevel.mp (π.adρs_mem _ hv) x (hs x hx).2)).symm
  have hMi := (hM (Set.mem_range_self i)).trans (le_max_left M 1)
  refine ⟨((ha i).1.continuous.comp continuous_arch).mul (hc.comp continuous_finite),
    ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hg
    exact ⟨(ha i).2.2 (subset_tsupport _ hx), (hs _ hy).1⟩
  · intro g
    rw [norm_mul]
    calc
      _ ≤ B i * (C * m ^ D) := mul_le_mul (hB _ _) (hb _) (norm_nonneg _)
        ((norm_nonneg _).trans (hB i 1))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul ((le_max_left ..).trans hMi)
          (pow_le_pow_right₀ (by exact_mod_cast hm) (le_max_right ..)) (by positivity)
          (zero_le_one.trans (le_max_right ..))
  · calc
      _ ≤ ((xs i).map norm).prod * π.aSemi (xs i).length v :=
        π.arch.norm_dρs_le (xs i) v.val
      _ ≤ _ := mul_le_mul ((le_max_right ..).trans hMi)
        (π.aSemi_mono ((hd (Set.mem_range_self i)).trans (le_max_left ..)) _)
        (apply_nonneg _ _) (zero_le_one.trans (le_max_right ..))

end Parametrix

end OAI.NumberTheory.Langlands
