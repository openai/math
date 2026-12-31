module

public import OAI.NumberTheory.Langlands.Tower.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# A ring of functions and its uniform closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

variable {C U B : Type} [NormedField C] [CommRing B] (e : U → B →+* C)

def CloseGen (f : U → C) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : B, ∀ x, ‖f x - e x b‖ ≤ ε

namespace CloseGen

theorem of_eq {f : U → C} {b : B} (h : ∀ x, f x = e x b) : CloseGen e f :=
  fun ε hε => ⟨b, fun x => by rw [h, sub_self, norm_zero]; exact hε.le⟩

variable [IsUltrametricDist C]
open IsUltrametricDist (norm_add_le_max)

theorem closed {f : U → C}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, CloseGen e g ∧ ∀ x, ‖f x - g x‖ ≤ ε) :
    CloseGen e f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h ε hε
  obtain ⟨b, hb⟩ := hg ε hε
  refine ⟨b, fun x => ?_⟩
  rw [← sub_add_sub_cancel (f x) (g x)]
  exact (norm_add_le_max ..).trans (max_le (hfg x) (hb x))

theorem uniform [UniformSpace U] (hu : ∀ b, UniformContinuous (fun x => e x b))
    {f} (hf : CloseGen e f) : UniformContinuous f := by
  refine Metric.uniformity_basis_dist.tendsto_right_iff.mpr (fun ε hε => ?_)
  obtain ⟨δ, hd, hde⟩ := exists_between hε
  obtain ⟨b, hb⟩ := hf δ hd
  refine (Metric.uniformity_basis_dist.tendsto_right_iff.mp (hu b) ε hε).mono ?_
  have h (x) : dist (f x) (e x b) < ε := by simpa only [dist_eq_norm] using (hb x).trans_lt hde
  intro x hx
  exact (dist_triangle_max _ _ _).trans_lt (max_lt (h _) <|
    (dist_triangle_max _ _ _).trans_lt (max_lt hx ((dist_comm ..).trans_lt (h _))))

theorem bounded (hbd : ∀ b, ∃ M, ∀ x, ‖e x b‖ ≤ M) {f} (hf : CloseGen e f) : ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨b, hb⟩ := hf 1 one_pos
  obtain ⟨M, hM⟩ := hbd b
  refine ⟨max 1 M, fun x => ?_⟩
  rw [← sub_add_cancel (f x) (e x b)]
  exact (norm_add_le_max ..).trans (max_le_max (hb x) (hM x))

omit [IsUltrametricDist C] in
private theorem approx_right {f} (hf : CloseGen e f) (g : U → C)
    (hg : ∃ M, ∀ x, ‖g x‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b, ∀ x, ‖f x * g x - e x b * g x‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hg
  have hm : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  obtain ⟨b, hb⟩ := hf _ (div_pos hε hm)
  refine ⟨b, fun x => ?_⟩
  rw [← sub_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left ((hM x).trans (le_max_right _ _)) (norm_nonneg _)).trans
    ((le_div_iff₀ hm).mp (hb x))

def algebra (hbd : ∀ b, ∃ M, ∀ x, ‖e x b‖ ≤ M)
    (hc : ∀ c : C, ∃ b, ∀ x, c = e x b) : Subalgebra C (U → C) where
  carrier := {f | CloseGen e f}
  algebraMap_mem' c := by
    obtain ⟨_, h⟩ := hc c
    exact of_eq e h
  add_mem' {f g} hf hg := by
    intro ε hε
    obtain ⟨a, ha⟩ := hf ε hε
    obtain ⟨b, hb⟩ := hg ε hε
    refine ⟨a + b, fun x => ?_⟩
    rw [map_add, Pi.add_apply, ← sub_add_sub_comm]
    exact (norm_add_le_max ..).trans (max_le (ha x) (hb x))
  mul_mem' {f g} hf hg := by
    intro ε hε
    obtain ⟨a, ha⟩ := approx_right e hf g (bounded e hbd hg) hε
    obtain ⟨b, hb⟩ := approx_right e hg _ (hbd a) hε
    refine ⟨b * a, fun x => ?_⟩
    rw [map_mul, Pi.mul_apply, ← sub_add_sub_cancel _ (e x a * g x)]
    refine (norm_add_le_max ..).trans (max_le (ha x) ?_)
    rw [mul_comm _ (g x)]
    exact hb x

end CloseGen

end OAI.NumberTheory.Langlands.Tower
