module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CapsuleScan
import OAI.CategoryTheory.Langlands.GenRedGap

/-! # Generic gap detected by deep scan -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open Filter
open scoped Ac

variable [GenericKit.{0}]
  {I : Type*} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*}
  (c : Capsule C sites)

abbrev barometer (i : I) (H α : ℝ) (q : Sb (gen (C i) (c.bundle i))) :=
  c.scan i H H α (genRed H q)

variable {c} {i : I} {α : ℝ} {q : Sb (gen (C i) (c.bundle i))} {x y : sites i}

lemma breach (ha : 0 < α) (bad : 2 * α * c.mass i < gap (c.cut i x) q)
    (L : ℝ) : ∃ H ≥ L, c.barometer i H α q x ≤ H/2 := by
  have h := (tendsto_gap_genRed (c.cut i x) q).eventually
    (lt_mem_nhds bad)
  obtain ⟨d,hd,e⟩ := ((eventually_gt_atTop (max 0 (L/2))).and h).exists
  have dp : 0 < d := lt_of_le_of_lt (le_max_left ..) hd
  refine ⟨2*d,by grind,?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  by_contra! high
  have low := c.scan_test (by positivity) le_rfl ha dp.le high
  rw [rainCost,genTail_of_le (by linarith),Mor.gap_gc,genRed_up,div_le_iff₀ (c.mass_pos i)] at low
  exact ((lt_div_iff₀ dp).mp e).not_ge (low.trans_eq (by ring))

lemma breach_follows (ha : 0 < α) {H} (hp : 0 < H)
    (low : c.barometer i H α q x ≤ 3 * H / 4)
    (close : gap (genRed H (c.cut i x)) (genRed H (c.cut i y)) ≤ α / 8 * c.mass i * H) :
    α / 8 * c.mass i ≤ gap (c.cut i y) q := by
  have h := (c.scan_lower hp.le le_rfl ha (Set.right_mem_Icc.mpr hp.le)).trans low
  rw [rainCost,genTail_self, sub_le_comm,le_div_iff₀ ha,le_div_iff₀ (c.mass_pos _)] at h
  have h' := h.trans ((gap_triangle ..).trans
    (add_le_add close ((genRedMono H _).gap_le _ _)))
  rw [genRedMono_scale,max_eq_left hp.le] at h'
  apply le_of_mul_le_mul_left _ hp
  linarith only [h']
