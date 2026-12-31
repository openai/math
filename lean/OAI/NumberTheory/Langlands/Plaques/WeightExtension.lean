module

public import OAI.NumberTheory.Langlands.Plaques.PlaqueWeightBound
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging extends the independent plaque readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Topology.Langlands

open MeasureTheory Filter _root_.Topology Set MulOpposite

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable [IsTopologicalGroup J]
variable {P : Plaques J D} {U V : Subgroup J} {O : Set J}

lemma continuous_act_chip (x : P.weights) :
    Continuous (fun j : J => act j x.val) := by
  rw [continuous_iff_continuousAt]
  intro i
  apply tendsto_const_nhds.congr'
  have tc : Tendsto (fun j => i⁻¹*j) (𝓝 i) (𝓝 1) := by
    simpa using (show Continuous (fun j => i⁻¹*j) by fun_prop).tendsto i
  filter_upwards [tc.eventually (P.weights_smooth x.2)] with j hj
  simpa [← act_mul] using (congrArg (act i) hj).symm

variable [T2Space J] [MeasurableSpace J] [BorelSpace J]
variable (vol : Measure J) [vol.IsHaarMeasure]

private lemma ia (hU : IsCO U) (x : P.weights) :
    IntegrableOn (fun j : J => act j x.val) (U : Set J) vol :=
  (continuous_act_chip x).continuousOn.integrableOn_compact hU.isCompact

private lemma flood_int (hU : IsCO U) (hV : IsCO V) (hVU : V ≤ U)
    (hO : (U : Set J) ⊆ O) {a : Set D} (ha : P.Coin V O a) :
    (∫ j in (U : Set J), act j (ind a) ∂vol)
      = (vol.real (V : Set J) : ℂ) • ind (flood U a) := by
  ext x
  change (evalCLM x) _ = _
  have hh : IntegrableOn (fun j : J => act j (ind a)) U vol :=
    ia vol hU (P.chip ha.small)
  rw [← (evalCLM x).integral_comp_comm hh]
  simp only [evalCLM_apply, act_apply, BFun.smul_apply, ind_apply]
  by_cases hx : x ∈ flood U a
  · rw [indicator_of_mem hx]
    obtain ⟨i,hi,xi⟩ := hx
    let s := (i⁻¹ * ·) ⁻¹' (V : Set J)
    have sm : MeasurableSet s := hV.isOpen.measurableSet.preimage (by fun_prop)
    have su : s ⊆ U := fun j hj => by
      have : i⁻¹*j ∈ U := hVU hj
      simpa using U.mul_mem hi this
    trans ∫ j in (U : Set J), s.indicator (fun _ => (1:ℂ)) j ∂vol
    · apply setIntegral_congr_fun hU.isOpen.measurableSet
      intro j hj
      have eq : op (i⁻¹*j) • op i • x = op j • x := by simp [mul_smul]
      have e : op j • x ∈ a ↔ j ∈ s := by
        rw [← eq]
        constructor
        · intro d
          by_contra hn
          exact disjoint_left.mp (ha.indep (i⁻¹*j) ⟨hO (U.mul_mem (U.inv_mem hi) hj),hn⟩) xi d
        · intro hv
          exact (ha.fixed.memFD (show i⁻¹*j ∈ V from hv) _).mpr xi
      by_cases m : j ∈ s
      · exact (indicator_of_mem (e.mpr m) _).trans (indicator_of_mem m (fun _ => (1:ℂ))).symm
      · exact (indicator_of_notMem (e.not.mpr m) _).trans (indicator_of_notMem m _).symm
    · rw [integral_indicator sm, setIntegral_const, measureReal_restrict_apply sm,
        inter_eq_self_of_subset_left su]
      simp [Measure.real,s,measure_preimage_mul]
  · rw [indicator_of_notMem hx, smul_zero]
    apply (setIntegral_congr_fun hU.isOpen.measurableSet _).trans (integral_zero _ _)
    intro j hj
    exact indicator_of_notMem (fun h => hx ⟨j,hj,h⟩) _

theorem coin_extension [vol.IsMulRightInvariant] (hU : IsCO U)
    (hO : Patrol U O) (col : P.Colorable U (O \ U)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, P.CoinAdd U O t → ∀ C : ℝ,
      (∀ b, P.Coin U O b → ‖t b‖ ≤ C) →
      ∃ f : P.weights →L[ℂ] ℂ, ‖f‖ ≤ K*C ∧
        (∀ j ∈ U, ∀ x, f (P.rep j x) = f x) ∧
        (∀ V : Subgroup J, IsCO V → V ≤ U → ∀ b (h : P.Coin V O b),
          f (P.chip h.small) = vol.real V * t (flood U b)) := by
  obtain ⟨K,hK,build⟩ := exists_bounded_test col
  refine ⟨vol.real U * K, mul_nonneg measureReal_nonneg hK, ?_⟩
  intro t ht C hc
  obtain ⟨g,ng,hg⟩ := build t ht C hc
  let A : P.weights →ₗ[ℂ] BFun D := {
    toFun := fun x => ∫ j in (U : Set J), act j x.val ∂vol
    map_add' := fun x y => by
      simpa using integral_add (ia vol hU x) (ia vol hU y)
    map_smul' := fun r x => by simp [integral_smul] }
  have nA (x) : ‖A x‖ ≤ vol.real U * ‖x‖ := by
    rw [mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hU.isCompact.measure_lt_top
      (fun _ _ => norm_le (norm_nonneg _) fun _ => norm_apply_le x.val _)
  let B := A.mkContinuous _ nA
  refine ⟨g.comp B,?_,?_,?_⟩
  · rw [mul_assoc,mul_comm]
    exact (g.opNorm_comp_le B).trans (mul_le_mul ng
      (B.opNorm_le_bound measureReal_nonneg nA) (norm_nonneg _) ((norm_nonneg _).trans ng))
  · intro j hj x
    change g (∫ i in (U : Set J), act i (act j x.val) ∂vol) = g (∫ i in (U : Set J), act i x.val ∂vol)
    simp only [← act_mul]
    congr 1
    have pre : (· * j) ⁻¹' U = (U : Set J) := by
      ext i
      exact U.mul_mem_cancel_right hj
    simpa only [pre] using (measurePreserving_mul_right vol j).setIntegral_preimage_emb
      (Homeomorph.mulRight j).toMeasurableEquiv.measurableEmbedding (fun i => act i x.val) U
  · intro V hV hVU b hb
    change g (∫ i in (U : Set J), act i (ind b) ∂vol) = _
    rw [flood_int vol hU hV hVU hO.sub hb,map_smul,hg _ (hb.pay hO hU hVU)]
    rfl
end OAI.NumberTheory.Langlands.Plaques

namespace OAI.NumberTheory.Langlands.Plaques

open Set _root_.Topology

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable (P : Plaques J D)

/-- Extension/testing criterion with arbitrarily small level. -/
lemma coin_test (q : P.weights → Prop) (hc : IsClosed {x | q x}) (h0 : q 0)
    (ha : ∀ x y, q x → q y → q (x+y)) (hm : ∀ (c : ℂ) x, q x → q (c • x))
    (test : ∀ s ∈ 𝓝 (1:J), ∃ (U : Subgroup J) (O : Set J), (U : Set J) ⊆ s ∧
      P.Colorable U (O \ U) ∧ ∀ a (h : P.Coin U O a), q (P.chip h.small))
    (x) : q x := by
  apply P.weight_test q hc h0 _ ha hm x
  intro b hb
  obtain ⟨U,O,sub,⟨n,z,hz,_,cover⟩,tests⟩ := test _ (P.smooth (P.sub hb))
  suffices ∀ t : Finset (Fin n), ∀ a (h : a ∈ P.small), Fixed U a →
      a ⊆ ⋃ i ∈ t, z i → q (P.chip h) by
    exact this Finset.univ b hb (fun _ hj => sub hj) (by simp [cover])
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro a h _ e
    simp at e
    subst a
    simpa
  | @insert i t _ ih =>
    intro a h hf e
    have c : P.Coin U O (a ∩ z i) :=
      ⟨P.mono (P.alg.inter_mem (P.sub h) (hz i).1) h inter_subset_left,
       fun j hj => by rw [preimage_inter,hf j hj,(hz i).2.1 j hj],
       fun j hj => ((hz i).2.2 j hj).mono inter_subset_right (preimage_mono inter_subset_right)⟩
    have d := ih (a \ z i)
      (P.mono (P.alg.sdiff_mem (P.sub h) (hz i).1) h sdiff_subset)
      (fun j hj => by rw [preimage_sdiff,hf j hj,(hz i).2.1 j hj]) (by
        intro d hd
        obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp (e hd.1)
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact (hd.2 h).elim
        · exact mem_iUnion₂.mpr ⟨l,hl,h⟩)
    have k := ha _ _ (tests _ c) d
    rw [← P.chip_union] at k
    · simpa using k
    · exact disjoint_left.mpr fun _ h h' => h'.2 h.2

end OAI.NumberTheory.Langlands.Plaques
