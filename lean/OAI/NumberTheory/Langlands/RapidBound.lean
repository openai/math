module

public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic

/-!
# Promoting compact-set estimates to seminorm bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- A quantitative boundedness argument at fixed level. -/
lemma HilbRep.uniform_aSemi (π : HilbRep G) {ι : Type*} (m : ℕ)
    (B : ι → π.ASmooth → ℝ) (hsm : ∀ i (c : ℂ) v, B i (c • v) = ‖c‖ * B i v)
    (hc : ∀ {s : Set (π.aLevel m)}, IsCompact s → ∃ C : ℝ, ∀ v ∈ s, ∀ i, B i v ≤ C) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ v ∈ π.aLevel m, ∀ i, B i v ≤ C * π.aSemi d v := by
  by_contra! h
  have bad (d : ℕ) : ∃ (v : π.aLevel m) (i : ι),
      π.aSemi d v < (d + 1 : ℝ)⁻¹ ∧ B i v = d + 1 := by
    let t : ℝ := d + 1
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨v, hv, i, hi⟩ := h d (t * t) (mul_pos ht ht)
    have hpos : 0 < B i v :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (apply_nonneg _ _)) hi
    let c := t / B i v
    have hn : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (div_nonneg ht.le hpos.le)
    refine ⟨(c : ℂ) • (⟨v, hv⟩ : π.aLevel m), i, ?_, ?_⟩
    · change π.aSemi d ((c : ℂ) • v) < t⁻¹
      rw [map_smul_eq_mul, hn]
      dsimp only [c]
      field_simp
      nlinarith
    · change B i ((c : ℂ) • v) = t
      rw [hsm, hn]
      exact div_mul_cancel₀ _ hpos.ne'
  choose v i hv he using bad
  have hzero : Tendsto v atTop (𝓝 0) := by
    rw [tendsto_subtype_rng, π.withSeminorms_aSemi.tendsto_nhds]
    intro d ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop d] with k hk hkd
    change π.aSemi d ((v k).val - 0) < ε
    rw [sub_zero]
    refine (π.aSemi_mono hkd _).trans_lt ((hv k).trans ?_)
    rw [inv_lt_comm₀ (by positivity) hε]
    exact hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
  obtain ⟨C, hC⟩ := hc hzero.isCompact_insert_range
  obtain ⟨k, hk⟩ := exists_nat_gt C
  exact ((he k).symm.trans_le (hC _ (Set.mem_insert_of_mem _ (Set.mem_range_self k)) _)).not_gt
    (hk.trans (lt_add_one _))

lemma AutoRealization.rapid_of_compact [NeZero n] {π : HilbRep G} (r : AutoRealization π)
    (hu : π.Unitary) (D m : ℕ)
    (h : ∀ {s : Set (π.aLevel m)}, IsCompact s → ∃ C : ℝ,
      ∀ v ∈ s, ∀ g, detNorm g = 1 → ‖r.form v.val g‖ * qheight g ^ D ≤ C) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ v ∈ π.aLevel m, ∀ g, ‖r.form v g‖ * qheight (centered g) ^ D ≤ C * π.aSemi d v := by
  let B (g : {g : G // detNorm g = 1}) v := ‖r.form v g.val‖ * qheight g.val ^ D
  have hsm : ∀ g (c : ℂ) v, B g (c • v) = ‖c‖ * B g v := by
    intros
    unfold B
    rw [map_smul, Pi.smul_apply, norm_smul, mul_assoc]
  have hb : ∀ {s : Set (π.aLevel m)}, IsCompact s → ∃ C : ℝ, ∀ v ∈ s, ∀ g, B g v.val ≤ C := by
    intro s hs
    obtain ⟨C, hC⟩ := h hs
    exact ⟨C, fun v hv g => hC v hv g.val g.property⟩
  obtain ⟨d, C, hC, hc⟩ := π.uniform_aSemi m B hsm hb
  refine ⟨d, C, hC, fun v hv g => ?_⟩
  let z := split n F (logDet g)
  have hz : ∀ k, Commute z k := split_commute _
  have he : r.form v g = r.form (π.aρ z v) (centered g) := by
    rw [← form_mul, ← (hz _).eq, split_mul_centered]
  rw [he]
  exact (hc _ (π.aρ_center_mem hz hv) ⟨_, detNorm_centered g⟩).trans
    (mul_le_mul_of_nonneg_left (π.aSemi_aρ_center_le hu hz _ _) hC.le)

end OAI.NumberTheory.Langlands
