module

public import OAI.NumberTheory.Langlands.Near.Disk
public import OAI.NumberTheory.Langlands.Near.Gram

/-!
# Disk samples: duality via clearing determinant zeros
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc

section
variable {X H K : Type} [NormedField K] [Fintype H] [DecidableEq H]

structure DualPair (A : Scalars (X × H) K) (v : ℝ) where
  f : H → Column X H K
  g : H → Column X H K
  f_mem : ∀ i, f i ∈ A
  g_mem : ∀ i, g i ∈ A
  dual : Dual f g 1
  forward : ∀ i, ‖f i‖ ≤ 1
  back : ∀ i, ‖g i‖ ≤ v

lemma coframe_bound [IsUltrametricDist K] [Nonempty X] [Nonempty H]
    {F : H → Column X H K} (h : ∀ i, ‖F i‖ ≤ 1) (i : H) : ‖coframe F i‖ ≤ 1 := by
  have hM : ∀ i j, gram F i j ∈ unitBall _ := fun i j =>
    (norm_sumAt id _).trans ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (h j)))
  unfold coframe
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro j _
  apply (norm_mul_le ..).trans
  rw [norm_base]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((adjugate_mem _ _ hM).2 i j)).trans (h j)

end

namespace Samples

variable {p : ℕ} [Fact p.Prime] {H : Type}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (S : Samples (analytic p) H)

variable [Fintype H]

lemma pin_mul (x : D p) {f} (hf : f ∈ S.A) : ‖base (pin x) * f‖ = ‖f‖ := by
  rw [S.norm_base_mul analytic_mul (pin_mem x) hf, norm_pin, one_mul]

lemma pin_cancel (x : D p) {f g} (hf : f ∈ S.A) (hg : g ∈ S.A)
    (e : base (pin x) * f = base (pin x) * g) : f = g := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← S.pin_mul x (sub_mem hf hg), mul_sub, e, sub_self, norm_zero]

lemma pin_divide (x : D p) (f) (hf : f ∈ S.A) (hx : ∀ k, f (x,k) = 0) :
    ∃ g ∈ S.A, base (pin x) * g = f ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨g, hg, rfl⟩ := S.divide x (pin_div x) hf hx
  exact ⟨g, hg, rfl, (S.pin_mul _ hg).ge⟩

variable [DiskLaw] [DecidableEq H]

lemma clear {F : H → Column (D p) H (Cp p)} (m : ∀ i, F i ∈ S.A)
    {c : ℝ} (b : ∀ i, ‖F i‖ ≤ c) (v : 0 < ‖volume F‖) :
    ∃ f g, (∀ i, f i ∈ S.A) ∧ (∀ i, g i ∈ S.A) ∧ Dual f g 1 ∧
      (∀ i, ‖f i‖ ≤ c) ∧ (c = 1 → ∀ i, ‖g i‖ ≤ ‖volume F‖⁻¹) := by
  let P := fun f : H → Column (D p) H (Cp p) => (∀ i, f i ∈ S.A) ∧ ∀ i, ‖f i‖ ≤ c
  obtain ⟨f, ⟨fm, fb⟩, n, perf⟩ := remove_zeros P volume (fun _ h => S.volume_mem h.1) 2
    (by decide) (fun _ h x e => by
      obtain ⟨g, gm, gb, ge⟩ := S.desingularize x _ (S.pin_divide x) h.1 h.2 e
      exact ⟨g, ⟨gm, gb⟩, ge⟩)
    F ⟨m, b⟩ v
  obtain ⟨d, hd, inv⟩ := perf.inv
  have h := (dual_coframe f).scale d
  rw [mul_comm _ (volume f), inv] at h
  refine ⟨_, _, fm, fun i => mul_mem (S.lift hd) (S.coframe_mem fm i), h, fb, ?_⟩
  rintro rfl i
  apply (norm_mul_le ..).trans
  rw [norm_base]
  apply (mul_le_of_le_one_right (norm_nonneg _) (coframe_bound fb i)).trans
  rw [inv_eq_one_div, le_div_iff₀' v, ← n, ← analytic_mul _ (S.volume_mem fm) _ hd, inv, norm_one]

lemma duals {F : H → Column (D p) H (Cp p)} (m : ∀ i, F i ∈ S.A)
    (b : ∀ i, ‖F i‖ ≤ 1) {v : ℝ} (vp : 0 < v) (h : v⁻¹ ≤ ‖volume F‖) :
    Nonempty (DualPair S.A v) := by
  obtain ⟨_, _, fm, gm, d, cf, cg⟩ := S.clear m b ((inv_pos.mpr vp).trans_le h)
  exact ⟨⟨_, _, fm, gm, d, cf, fun i => (cg rfl i).trans (by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr vp) h)⟩⟩

omit [DecidableEq H] in
lemma disk_closed : IsClosed (S.A : Set (Column (D p) H (Cp p))) := by
  classical
  obtain ⟨f, m, e⟩ := S.volume_one 0
  obtain ⟨_, b⟩ := (Set.finite_range (fun i => ‖f i‖)).bddAbove
  obtain ⟨_, _, gm, hm, d, _⟩ := S.clear m (fun i => b ⟨i,rfl⟩) (lt_of_lt_of_le (by rw [e, norm_one]; exact zero_lt_one)
    ((volume f).le 0))
  exact S.closed_of_dual (closed_analytic p) gm hm d

end Samples
end OAI.NumberTheory.Langlands.Near
