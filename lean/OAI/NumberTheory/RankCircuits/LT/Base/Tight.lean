module
public import OAI.NumberTheory.RankCircuits.LT.Base.Haar

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

open scoped Pointwise

private lemma blichfeldt {c s : Set (Ade K)} (hc : IsCompact c)
    (h : ∀ x, ∃ a, x + diag a ∈ c)
    (hs : IsCompact s)
    (hμ : addHaar c < addHaar s) :
    ∃ a : Kˣ, diag a.val ∈ s - s := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  by_contra! hn
  let t (a : K) := c ∩ (· - diag a) ⁻¹' s
  have hp : Pairwise (Function.onFun Disjoint t) := by
    intro a b e
    refine Set.disjoint_left.mpr fun x ha hb => hn (Units.mk0 (a-b) (sub_ne_zero.mpr e))
      ⟨_, hb.2, _, ha.2, ?_⟩
    rw [Units.val_mk0, map_sub]
    exact sub_sub_sub_cancel_left ..
  have cover : s ⊆ ⋃ a : K, (· + diag a) ⁻¹' t a := by
    intro x hx
    obtain ⟨a,ha⟩ := h x
    exact Set.mem_iUnion.mpr ⟨a,ha,by simpa⟩
  apply hμ.not_ge
  refine (measure_mono cover).trans ((measure_iUnion_le _).trans ?_)
  simp_rw [measure_preimage_add_right]
  rw [← measure_iUnion hp (fun _ => hc.measurableSet.inter (hs.measurableSet.preimage (by fun_prop)))]
  exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

lemma dial_mass_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t => mass (dial K t)) atTop atTop := by
  simp_rw [mass_dial]
  exact (tendsto_pow_atTop (Module.finrank_pos (R:=ℚ) (M:=K)).ne').comp Real.tendsto_exp_atTop

lemma big_compact (K : Type) [Field K] [NumberField K]
    (r : ℝ≥0∞) (hr : r < ∞) :
    ∃ s : Set (Ade K), IsCompact s ∧ r < addHaar s := by
  have hp : addHaar (box K) ≠ 0 := (addHaar.measure_pos_of_mem_nhds box_mem).ne'
  have hl := ENNReal.tendsto_ofReal_atTop.comp (dial_mass_limit K)
  obtain ⟨t,ht⟩ := (hl.eventually (lt_mem_nhds (ENNReal.div_lt_top hr.ne hp))).exists
  refine ⟨_, box_compact.smul (dial K t), ?_⟩
  rw [measure_smul]
  exact (ENNReal.div_lt_iff (.inl hp) (.inr hr.ne)).mp ht

lemma reduce (K : Type) [Field K] [NumberField K] (R : ℝ) :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ x : (Ade K)ˣ, mass x ≤ R →
      ∃ a : Kˣ, (x * diagU a).val ∈ s := by
  obtain ⟨c,hc,h⟩ := cocompact K
  obtain ⟨s,hs,hμ⟩ := big_compact K (ENNReal.ofReal R * addHaar c)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top)
  refine ⟨s-s, by rw [sub_eq_add_neg]; exact hs.add hs.neg, fun x hx => ?_⟩
  have hv : addHaar c < addHaar (x⁻¹ • s) := by
    by_contra! hn
    apply hμ.not_ge
    calc
      _ = ENNReal.ofReal (mass x) * addHaar (x⁻¹ • s) := by rw [← measure_smul, smul_inv_smul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hx) hn
  obtain ⟨a,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,e⟩ := blichfeldt hc h (hs.smul x⁻¹) hv
  refine ⟨a,u,hu,v,hv,?_⟩
  change u-v = x • diag _
  rw [← e, smul_sub, smul_inv_smul, smul_inv_smul]

lemma cocompactU (K : Type) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ c : Set (Ade K)ˣ, IsCompact c ∧ ∀ x : (Ade K)ˣ, mass x ∈ Set.Icc r R →
      ∃ a : Kˣ, x * diagU a ∈ c := by
  obtain ⟨s,hs,h⟩ := reduce K R
  obtain ⟨t,ht,g⟩ := reduce K r⁻¹
  let d := (fun y : K => diag (y⁻¹)) '' (diag ⁻¹' (s * t))
  have hd : IsCompact d := ((finite_diag (hs.mul ht)).image _).isCompact
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hs.prod ((ht.mul hd).image MulOpposite.opHomeomorph.continuous)), fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := h x hx.2
  obtain ⟨b,hb⟩ := g x⁻¹ (by rw [mass_inv]; simpa using one_div_le_one_div_of_le hr hx.1)
  have hd' : (diagU ((a*b)⁻¹)).val ∈ d := by
    refine ⟨(a*b).val, ⟨_,ha,_,hb,?_⟩, (congrArg diag (Units.val_inv_eq_inv_val _).symm)⟩
    exact congrArg Units.val (show x * diagU a * (x⁻¹ * diagU b) = diagU (a*b) by
      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, map_mul])
  refine ⟨a,ha,(x * diagU a)⁻¹.val, ⟨_,hb,_,hd',?_⟩,rfl⟩
  exact congrArg Units.val (show x⁻¹ * diagU b * diagU ((a*b)⁻¹) = (x * diagU a)⁻¹ by
    rw [map_inv, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, mul_inv])
