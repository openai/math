module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Hall
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! A measurable adelic modular domain, of finite covolume. Right translation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
namespace Floor
open MeasureTheory Set TopologicalSpace Topology Auto UpperHalfPlane ModularGroup
open scoped ENNReal

open MeasurableSpace

def seed : X → ℝ := embeddingReal _ ∘ mapNatBool X

def tiled : Set X := {x | x ∈ box ∧ ∀ g : QG, g • x ∈ box → seed x ≤ seed (g • x)}

theorem measurableTiled : MeasurableSet tiled := by
  have ms : Measurable seed := (measurable_embeddingReal _).comp (measurable_mapNatBool X)
  simp only [tiled, imp_iff_not_or, Set.ofPred_and, ofPred_forall, Set.ofPred_or]
  refine measurableBox.inter (MeasurableSet.iInter fun g => ?_)
  exact ((measurable_const_smul g) measurableBox).compl.union
    (measurableSet_le ms (ms.comp (measurable_const_smul g)))

theorem inTiled (x : X) : ∃! g : QG, g • x ∈ tiled := by
  have inj : Function.Injective seed :=
    (measurableEmbedding_embeddingReal _).injective.comp (injective_mapNatBool X)
  obtain ⟨g,hg⟩ := coverBox x
  obtain ⟨h,hh,hmin⟩ := Set.exists_min_image _ (fun h : QG => seed (h • g • x))
    (finiteReturns hg) ⟨1, by simpa⟩
  have e (j : QG) (hj : j • x ∈ box) : seed ((h*g) • x) ≤ seed (j • x) := by
    simpa [mul_smul] using hmin (j*g⁻¹) (by simpa [mul_smul])
  rw [mem_ofPred_eq, ← mul_smul] at hh
  refine ⟨h*g, ⟨hh, fun j => by rw [← mul_smul]; exact e _⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  apply free x; apply inj
  specialize hj' (h*g*j⁻¹)
  rw [mul_smul, inv_smul_smul] at hj'
  exact le_antisymm (hj' hh) (e j hj)

theorem domain : IsFundamentalDomain QG tiled μ :=
  .mk' measurableTiled.nullMeasurableSet inTiled

theorem finiteTiled : μ tiled < ∞ :=
  lt_of_le_of_lt (measure_mono (fun _ h => h.1)) finiteBox

theorem posTiled : μ tiled ≠ 0 := domain.measure_ne_zero (NeZero.ne _)

def shift (k : GA) : X ≃ₜ X := (Homeomorph.refl ℍ).prodCongr (Homeomorph.mulRight k)

theorem shift_smul (k : GA) (g : QG) (x : X) :
    shift k (g • x) = g • shift k x := Prod.ext rfl (mul_assoc ..)

theorem domain_shift (k : GA) : IsFundamentalDomain QG (shift k ⁻¹' tiled) μ := by
  refine .mk' (measurableTiled.preimage (shift k).measurable).nullMeasurableSet fun x => ?_
  simpa only [mem_preimage, shift_smul] using inTiled (shift k x)

theorem preserving (k : GA) : MeasurePreserving (shift k) μ μ := by
  have hm := (shift k).measurable
  have hm' : Measure.map (shift k) μ = Measure.modularCharacterFun k • μ := by
    change Measure.map (Prod.map id (· * k)) (volume.prod Measure.haar) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id'.mul_const k), Measure.map_id,
      Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.prod_smul_right]
  have hv := (domain_shift k).measure_eq domain
  rw [← Measure.map_apply hm measurableTiled, hm', Measure.smul_apply] at hv
  have one : Measure.modularCharacterFun k = 1 := by
    apply ENNReal.coe_injective
    apply ENNReal.mul_left_inj posTiled finiteTiled.ne |>.mp
    rw [ENNReal.coe_one, one_mul]; exact hv
  rw [one, one_smul] at hm'
  exact ⟨hm,hm'⟩

variable {f : X → ℂ}

theorem integral_shift (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (k : GA) :
    ∫ x in tiled, f (shift k x) ∂μ = ∫ x in tiled, f x ∂μ := by
  have hf' (g : QG) (x) : f (shift k (g • x)) = f (shift k x) := by rw [shift_smul, hf]
  exact (domain.setIntegral_eq (domain_shift k) hf').trans
    ((preserving k).setIntegral_preimage_emb (shift k).toMeasurableEquiv.measurableEmbedding f _)

open Filter
theorem ae_zero (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (hc : Continuous f)
    (ha : f =ᵐ[μ.restrict tiled] 0) : f = 0 := by
  rw [← hc.ae_eq_iff_eq μ continuous_zero, EventuallyEq, ae_iff, domain.measure_eq_tsum]
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableTiled] at ha
  refine ENNReal.tsum_eq_zero.mpr fun g => measure_mono_null ?_ ha
  rintro _ ⟨⟨x,hx,rfl⟩,ht⟩
  exact ⟨by simpa [hf] using hx, ht⟩

end Floor
end OAI.NumberTheory.RankCircuits.XL.Classic
