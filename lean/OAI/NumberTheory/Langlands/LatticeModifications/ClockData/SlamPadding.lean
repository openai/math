module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Color inventories: interior-ray padding

For any finite palette of clock configurations with lengths in an open chamber,
earn strictly positive rational representations of the **same** nominal lengths
in a larger palette. No rationality of lengths needed. Thus this can be combined
with any other augmentation (e.g., a specified probe/kiosk or directions affinely
spanning the dial). The loan is for any **added** columns too; the last padding colors
themselves need not be borrowed as interior rays.

For station use, one can just build all of this into the definition of the station.
The lemma about representations concerns the nominal widths used to name prices
(or choose rays of prices); this is not a comparison across stations in itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false

open Filter
open scoped Topology


variable {Leg : Type} [Fintype Leg]
variable (c : ClockData Leg)
variable {X : Type} [Fintype X]

/-- Positive rational representation of a column in terms of inventory columns. -/
def Pitch (m : X → c.Color) (t : c.Color) : Prop :=
  ∃ r : X → ℚ, (∀ i, 0 < r i) ∧ c.polar m (fun i ↦ (r i : ℝ)) = c.len t

variable {U : Set c.Color}

/-- Pad a finite inventory with one extra column per color, earning strictly positive
rational representations of all original columns within the padded inventory. -/
lemma pad_inventory (ho : IsOpen U) (v : X → c.Color) (hv : ∀ i, v i ∈ U) :
    ∃ m : X ⊕ X → c.Color,
      (∀ i, m i ∈ U) ∧ (∀ i, m (.inl i) = v i) ∧ (∀ i, c.Pitch m (v i)) := by
  classical
  let S := ∑ i, c.len (v i)
  have ha : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, (c.len (v i) - a • S) ∈ c.len '' U := by
    rw [eventually_all]

    intro i
    have h : Tendsto (fun a : ℝ ↦ c.len (v i) - a • S) (𝓝 0) (𝓝 (c.len (v i))) := by
      simpa using (show Continuous (fun a : ℝ ↦ c.len (v i) - a • S) from by fun_prop).tendsto 0
    exact h.eventually (c.image_len_mem_nhds _ (ho.mem_nhds (hv i)))
  let n := Fintype.card X
  have hb : ∀ᶠ a : ℝ in 𝓝 0, 0 < 2 - n * a := by
    have h : Continuous (fun a : ℝ ↦ 2 - n * a) := by fun_prop
    exact h.continuousAt.eventually (lt_mem_nhds (show 0 < (2:ℝ) - n * 0 by norm_num))
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (ha.and hb)
  obtain ⟨a, ap, aδ⟩ := exists_rat_btwn hδ
  obtain ⟨hcost, hpos⟩ := h (show (a : ℝ) ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ap]
    exact aδ)
  let q : ℚ := a / (2 - n * a)
  have qp : 0 < q := div_pos (by exact_mod_cast ap) (by exact_mod_cast hpos)
  choose w hw eq using hcost
  let m := Sum.elim v w
  refine ⟨m, ?_, fun _ ↦ rfl, ?_⟩
  · rintro (i | i)
    · exact hv i
    · exact hw i
  intro i
  refine ⟨fun j ↦ q + if j = Sum.inr i then 1 else 0,
    fun j ↦ add_pos_of_pos_of_nonneg qp (by split <;> norm_num), ?_⟩

  ext j
  simp only [polar, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_add, apply_ite (Rat.cast (K := ℝ)),
    Rat.cast_one, Rat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, m, Sum.elim_inl, Sum.elim_inr, eq,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
  have : ∑ i, c.len (v i) j = S j := (Finset.sum_apply ..).symm
  rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : (q : ℝ) * (2 - n * (a:ℝ)) = a := by
    dsimp [q]
    push_cast
    rw [div_mul_cancel₀ _ hpos.ne']
  dsimp [n] at hq
  linear_combination S j * hq

/-- Spine then pad: first append probe colors to span letters, then pad the augmented
palette, gaining representations for those colors too. -/
lemma pad_span (ho : IsOpen U) (v : X → c.Color) (hv : ∀ i, v i ∈ U) (h : X) :
    ∃ m : (X ⊕ c.Jump) ⊕ (X ⊕ c.Jump) → c.Color,
      (∀ i, m i ∈ U) ∧ (∀ i, m (.inl (.inl i)) = v i) ∧
      (∀ i, c.Pitch m (v i)) ∧ Function.Surjective (c.polar m) := by
  classical
  let e : c.Jump → c.Jump → ℝ := fun (j : c.Jump) ↦ Pi.single j (1 : ℝ)
  have ha : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, (c.len (v h) + a • e i) ∈ c.len '' U := by
    rw [eventually_all]
    intro i
    have hz : Tendsto (fun a : ℝ ↦ c.len (v h) + a • e i) (𝓝 0) (𝓝 (c.len (v h))) := by
      simpa using (show Continuous (fun a : ℝ ↦ c.len (v h) + a • e i) from by fun_prop).tendsto 0
    exact hz.eventually (c.image_len_mem_nhds _ (ho.mem_nhds (hv h)))
  obtain ⟨a, ap, hz⟩ := ((eventually_mem_nhdsWithin.and (ha.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))))).exists
  change 0 < a at ap
  choose w hw eq using hz

  obtain ⟨m, hm, em, pm⟩ := c.pad_inventory ho (Sum.elim v w) (by
    rintro (i | i)
    · exact hv i
    · exact hw i)
  refine ⟨m, hm, fun i ↦ em (.inl i), fun i ↦ pm (.inl i), ?_⟩
  let L := (c.polar m).range
  have basis (k) : c.len (m k) ∈ L := by
    refine ⟨fun i ↦ if i=k then 1 else 0, ?_⟩
    ext
    simp [polar, ite_mul, -Fintype.sum_sum_type]
  have ev (j) : e j ∈ L := by
    have u := L.sub_mem (basis (.inl (.inr j))) (basis (.inl (.inl h)))
    rw [em, em, Sum.elim_inl, Sum.elim_inr, eq, add_sub_cancel_left] at u
    simpa [smul_smul, ap.ne'] using L.smul_mem a⁻¹ u
  intro x
  change x ∈ L
  suffices r : x = ∑ j, x j • e j by
    rw [r]
    exact L.sum_mem (fun j _ ↦ L.smul_mem _ (ev j))
  ext i
  simp [e, Finset.sum_apply, Pi.single_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
