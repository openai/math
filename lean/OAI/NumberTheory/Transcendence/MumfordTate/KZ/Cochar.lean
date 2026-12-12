module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CocharDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Uniqueness of the Hodge cocharacter up to conjugacy via a limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Filter Topology


open Matrix MHS

variable {n : Type} [DecidableEq n] [Fintype n]
variable {F : ℤ → Submodule ℂ (n → ℂ)}
variable {μ ν : ℂˣ →* GL n ℂ}

namespace GrSplitting

structure FiniteFil (F : ℤ → Submodule ℂ (n → ℂ)) : Prop where
  anti : Antitone F
  top : ∃ i, F i = ⊤
  bot : ∃ i, F i = ⊥

variable (hμ : GrSplitting F μ) (hν : GrSplitting F ν) (hF : FiniteFil F)
include hμ

lemma coeff : CoeffRegular (toRep μ) := (regular_iff_coeff_toRep μ).mp hμ.regular

include hF

lemma stable (i) : RepStable (toRep μ) (F i) := by
  intro t v hv
  change (μ t).val *ᵥ v ∈ F i
  exact (F i).sub_mem_iff_left ((F i).smul_mem ((t:ℂ)^i) hv) |>.mp
    (hF.anti (by omega : i ≤ i+1) (hμ.act i v hv t))

lemma weight_iff {i} {v} (hv : v ∈ cocharWeight (toRep μ) i)
    (hne : v ≠ 0) (j) : v ∈ F j ↔ j ≤ i := by
  obtain ⟨b, hb⟩ := hF.bot
  obtain ⟨t, ht⟩ := hF.top
  obtain ⟨k, hk, mx⟩ := Int.exists_greatest_of_bdd (P := fun j => v ∈ F j)
    ⟨b, fun j hj => le_of_not_gt fun lt => hne (by simpa [hb] using hF.anti lt.le hj)⟩
    ⟨t, by rw [ht]; trivial⟩
  have eq : i=k := by
    let d : ℂˣ := Units.mk0 2 (by norm_num)
    have hd : (μ d).val *ᵥ v = _ := mem_cocharWeight.mp hv d
    have h := hμ.act k v hk d
    rw [hd, ← sub_smul] at h
    apply two_zpow_injective (k:=ℂ)
    by_contra ne
    have := mx _ (((F _).smul_mem_iff (sub_ne_zero.mpr ne)).mp h)
    omega
  rw [eq]
  exact ⟨mx j, fun le => hF.anti le hk⟩

lemma weightFiltration_eq (i) : weightFiltration μ i = F i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j, hj, hv⟩
    obtain rfl | hn := eq_or_ne v 0
    · exact (F i).zero_mem
    exact (hμ.weight_iff hF (mem_cocharWeight.mpr hv) hn i).mpr hj
  · intro v hv
    rw [← hμ.coeff.sum_cocharProj (Subset.refl _) v]
    refine (weightFiltration μ i).sum_mem fun j _ => ?_
    have w := hμ.coeff.cocharProj_mem j v
    obtain e | hn := eq_or_ne (weightProj (toRep μ) (zpowGroupHom j) v) 0
    · rw [e]; exact zero_mem _
    have le := (hμ.weight_iff hF w hn i).mp ((hμ.stable hF i).weightProj_mem _ hv)
    exact Submodule.subset_span ⟨j, le, mem_cocharWeight.mp w⟩

include hν

lemma limit_vec (v : n → ℂ) :
    ∃ w, Tendsto (fun t => (μ t * ν t⁻¹).val *ᵥ v) toZero (𝓝 w) := by
  induction v using hν.coeff.cochar_induction with
  | weight i v hv =>
    have e : ∀ t, (ν t).val *ᵥ v = (t:ℂ)^i • v := mem_cocharWeight.mp hv
    simp_rw [Units.val_mul, ← mulVec_mulVec, e, mulVec_smul, Units.val_inv_eq_inv_val,
      inv_zpow, ← zpow_neg]
    apply weightFiltration_limit
    rw [hμ.weightFiltration_eq hF, ← hν.weightFiltration_eq hF]
    exact Submodule.subset_span ⟨i, le_rfl, e⟩
  | add _ _ h h' =>
    simp_rw [mulVec_add]
    exact ⟨_, h.choose_spec.add h'.choose_spec⟩

lemma limit_val : ∃ A, Tendsto (fun t => (μ t * ν t⁻¹).val) toZero (𝓝 A) := by
  choose w hw using fun j => hμ.limit_vec hν hF (Pi.single j 1)
  refine ⟨of (fun i j => w j i), tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_⟩
  simpa [mulVec_single] using tendsto_pi_nhds.mp (hw j) i

lemma limit : HasFilterLimit μ ν 1 := by
  obtain ⟨A, hA⟩ := hμ.limit_val hν hF
  obtain ⟨B, hB⟩ := hν.limit_val hμ hF
  have h : Tendsto (fun t => Units.embedProduct _ (μ t * 1 * ν t⁻¹)) toZero
      (𝓝 (A, MulOpposite.op B)) := by
    simp_rw [mul_one]
    have hBinv : Tendsto (fun t => ((μ t * ν t⁻¹)⁻¹).val) toZero (𝓝 B) := by simpa using hB
    exact hA.prodMk_nhds ((MulOpposite.continuous_op.tendsto B).comp hBinv)
  have hc : IsClosed (range (Units.embedProduct (Matrix n n ℂ))) :=
    (Units.isClosedEmbedding_embedProduct (α := Matrix n n ℂ)).isClosed_range
  obtain ⟨g, hg⟩ := hc.mem_of_tendsto h
    (Eventually.of_forall fun t => mem_range_self _)
  rw [← hg] at h
  exact ⟨g, Units.isInducing_embedProduct.tendsto_nhds_iff.mpr h⟩

lemma conjugate {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (h : ∀ t, μ t ∈ G) (h' : ∀ t, ν t ∈ G) :
    ∃ g ∈ G, ∀ t, μ t = g * ν t * g⁻¹ :=
  (hμ.limit hν hF).conjugate hG h h' (one_mem _)

end GrSplitting

lemma gr_weight (hr : Regular μ) :
    GrSplitting (weightFiltration μ) μ where
  regular := hr
  act i v hv t := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, hv⟩ := hv
      rw [hv]
      obtain rfl | lt := hj.eq_or_lt
      · rw [sub_self]
        exact zero_mem _
      rw [← sub_smul]
      exact (weightFiltration μ _).smul_mem _ (Submodule.subset_span ⟨j, by omega, hv⟩)
    | zero => simp
    | add _ _ _ _ h h' =>
      rw [mulVec_add, smul_add, add_sub_add_comm]
      exact add_mem h h'
    | smul c v _ h =>
      rw [mulVec_smul, smul_comm ((t:ℂ)^i), ← smul_sub]
      exact (weightFiltration μ _).smul_mem _ h

lemma finite_weight (hr : Regular μ) :
    GrSplitting.FiniteFil (weightFiltration μ) where
  anti _ _ le := Submodule.span_mono (by
    rintro _ ⟨j, hj, h⟩; exact ⟨j, le.trans hj, h⟩)
  top := by
    obtain ⟨t, ht⟩ := (finite_cocharWeight (toRep μ)).bddBelow
    refine ⟨t, top_unique ?_⟩
    rw [← ((regular_iff_coeff_toRep μ).mp hr).iSup_cocharWeight]
    apply iSup_le
    intro i
    obtain e | ne := eq_or_ne (cocharWeight (toRep μ) i) ⊥
    · rw [e]; exact bot_le
    exact fun v hv => Submodule.subset_span ⟨i, ht ne, mem_cocharWeight.mp hv⟩
  bot := by
    obtain ⟨b, hb⟩ := (finite_cocharWeight (toRep μ)).bddAbove
    refine ⟨b+1, bot_unique (Submodule.span_le.mpr ?_)⟩
    rintro v ⟨j, hj, hv⟩
    have e : cocharWeight (toRep μ) j = ⊥ := by
      by_contra ne
      have := hb ne
      omega
    rw [← e]
    exact mem_cocharWeight.mpr hv

theorem assemblyStepCocharacterClass [HodgeSumMHS] : CocharacterClass := by
  intro n _ _ K I X h hX
  have e := HodgeSumMHS.exhausts hX
  let μ := e.hom.comp (MonoidHom.inl _ _)
  have hr : Regular μ := e.regular.comp (regular_id.prodMk regular_const)
  rw [funext (e.f_eq_weightFiltration (μ:=μ) (by intro; rfl))]
  refine ⟨μ, fun _ => rfl, gr_weight hr, fun ν hν hgr => ?_⟩
  exact hgr.conjugate (gr_weight hr) (finite_weight hr) (X.zClosed_mt h)
    hν (fun t => X.T_mem_mt _ _)

end OAI.NumberTheory.Transcendence.Groups
