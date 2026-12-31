module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Compactness of average traces

Used for limits of peak mask charges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting

open Filter _root_.Topology

variable {R : Roster} {D : Setting R} {I : Type*} {ν : D.Trace}

lemma Average.within (h : D.Average ν)
    {f : LocallyConstant D.Stone ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : ν f ∈ Set.Icc a b := by
  constructor
  · have t := h.nonneg (f - a • 1) (by
      intro x
      change 0 ≤ f x - a • (1 : ℝ)
      simpa using (hf x).1)
    simpa [map_sub, map_smul, h.total] using t
  · have t := h.nonneg (b • 1 - f) (by
      intro x
      change 0 ≤ b • (1 : ℝ) - f x
      simpa using (hf x).2)
    simpa [map_sub, map_smul, h.total] using t

lemma exists_average_ultralimit {u : Ultrafilter I} {s : I → D.Trace}
    (hs : ∀ᶠ i in (u : Filter I), D.Average (s i)) :
    ∃ ν, D.Average ν ∧ ∀ f, Tendsto (fun i => s i f) (u : Filter I) (𝓝 (ν f)) := by
  have pt (f : LocallyConstant D.Stone ℝ) :
      ∃ x, Tendsto (fun i => s i f) (u : Filter I) (𝓝 x) := by
    obtain ⟨a, ha⟩ := (isCompact_range f.continuous).bddBelow
    obtain ⟨b, hb⟩ := (isCompact_range f.continuous).bddAbove
    have hm : ∀ᶠ i in (u : Filter I), s i f ∈ Set.Icc a b :=
      hs.mono fun _ h => h.within fun x => ⟨ha ⟨x, rfl⟩, hb ⟨x, rfl⟩⟩
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
      (u.map fun i => s i f) (le_principal_iff.mpr hm)
    exact ⟨x, hx⟩
  choose v hv using pt
  let ν : D.Trace :=
    { toFun := v
      map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq
        (hv _) ((hv f).add (hv g)) (Eventually.of_forall fun i => map_add _ _ _)
      map_smul' := fun r f => tendsto_nhds_unique_of_eventuallyEq
        (hv _) ((hv f).const_smul r) (Eventually.of_forall fun i => map_smul _ _ _) }
  refine ⟨ν, ⟨⟨?_, ?_⟩, ?_⟩, hv⟩
  · intro f hf
    exact ge_of_tendsto (hv f) (hs.mono fun _ h => h.nonneg f hf)
  · intro f g j hfg
    exact tendsto_nhds_unique_of_eventuallyEq (hv f) (hv g)
      (hs.mono fun _ h => h.invariant f g j hfg)
  · exact tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (hs.mono fun _ h => h.total)

lemma amount_tendsto_of_pointwise {u : Filter I} {s : I → D.Trace}
    (h : ∀ f, Tendsto (fun i => s i f) u (𝓝 (ν f))) (a) :
    Tendsto (fun i => (s i).amount a) u (𝓝 (ν.amount a)) := by
  unfold Trace.amount
  split
  · exact h _
  · exact tendsto_const_nhds

lemma Balanced.normalize_average (h : D.Balanced ν) {c : ℝ} (hc : 0 < c) (hν : ν 1 = c) :
    D.Average (c⁻¹ • ν) where
  total := by change c⁻¹ * ν 1 = 1; rw [hν, inv_mul_cancel₀ hc.ne']
  nonneg f hf := mul_nonneg (inv_pos.mpr hc).le (h.nonneg f hf)
  invariant f g j hfg := congrArg (c⁻¹ * ·) (h.invariant f g j hfg)

lemma trace_amount_smul (r : ℝ) (a) :
    (r • ν : D.Trace).amount a = r * ν.amount a := by
  unfold Trace.amount
  split
  · rfl
  · rw [mul_zero]

lemma Balanced.amount_le_total (h : D.Balanced ν) (a) : ν.amount a ≤ ν 1 := by
  unfold Trace.amount
  split
  next ha =>
    rw [← sub_nonneg, ← map_sub]
    refine h.nonneg _ fun d => ?_
    change 0 ≤ 1 - LocallyConstant.charFn ℝ ha d
    by_cases hd : d ∈ a <;> simp [LocallyConstant.coe_charFn, hd]
  · exact h.nonneg _ fun _ => zero_le_one

lemma Balanced.exists_average_amount_eq (h : D.Balanced ν) {c : ℝ}
    (hν : ν 1 = c) (av : ¬ 0 < c → ∃ τ, D.Average τ) :
    ∃ τ, D.Average τ ∧ ∀ a, c * τ.amount a = ν.amount a := by
  by_cases hc : 0 < c
  · refine ⟨_, h.normalize_average hc hν, fun a => ?_⟩
    rw [trace_amount_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · obtain ⟨τ,hτ⟩ := av hc
    refine ⟨τ, hτ, fun a => ?_⟩
    have hp : ν.amount a ≤ c := hν ▸ h.amount_le_total a
    have hc' : c = 0 := le_antisymm (not_lt.mp hc) ((h.amount_nonneg _).trans hp)
    rw [hc', zero_mul]
    exact le_antisymm (h.amount_nonneg _) (hc' ▸ hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
