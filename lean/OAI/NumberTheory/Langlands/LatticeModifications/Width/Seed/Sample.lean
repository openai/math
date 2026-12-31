module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Peel
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Assignment
/-!
# Sampling a pad by Lipschitz discrepancy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed

open scoped BigOperators
open Real (exp)

variable {ι : Type} [Fintype ι] {D : Seed ι} {r : ℝ}

structure Sample (μ : D.Pad r) {V : Type} (v : V → ι → ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  nonempty : Nonempty V
  finite : Finite V
  bound [Fintype V] {K φ} : Test K φ → |(𝔼 i, φ (v i)) - μ.test φ| ≤ K * δ

namespace Sample

variable {μ : D.Pad r} {V W : Type} {v : V → ι → ℝ} {δ ε : ℝ}

lemma mono (h : Sample μ v δ) (hle : δ ≤ ε) : Sample μ v ε where
  nonneg := h.nonneg.trans hle
  nonempty := h.nonempty
  finite := h.finite
  bound hp := (h.bound hp).trans (mul_le_mul_of_nonneg_left hle hp.nonneg)

lemma equiv (h : Sample μ v δ) (e : W ≃ V) : Sample μ (v ∘ e) δ where
  nonneg := h.nonneg
  nonempty := h.nonempty.map e.symm
  finite := by let := h.finite; exact Finite.of_equiv V e.symm
  bound {_ K φ} hp := by
    let := h.finite
    let := Fintype.ofFinite V
    rw [Fintype.expect_equiv e (fun i => φ ((v ∘ e) i)) (φ ∘ v) (fun i => rfl)]
    exact h.bound hp


lemma of_bound [inst : Fintype V] [Nonempty V] (hn : 0 ≤ δ)
    (h : ∀ {K φ}, Test K φ → |(𝔼 i, φ (v i)) - μ.test φ| ≤ K * δ) :
    Sample μ v δ where
  nonneg := hn
  nonempty := inferInstance
  finite := inferInstance
  bound {inst' _ _} hp := by cases Subsingleton.elim inst' inst; exact h hp

lemma pad (h : Sample μ v δ) (P : Type) [Finite P] [Nonempty P] :
    Sample μ (fun i : V × P => v i.1) δ := by
  let := h.finite
  let := Fintype.ofFinite V
  let := h.nonempty
  let := Fintype.ofFinite P
  refine of_bound h.nonneg fun {_ _} hp => ?_
  simpa only [←Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using!
    h.bound hp

lemma change [Fintype V] (h : Sample μ v δ) {w : V → ι → ℝ}
    (small : 𝔼 i, ‖v i - w i‖ ≤ ε) : Sample μ w (δ + ε) := by
  have hn : 0 ≤ ε := (Finset.expect_nonneg fun _ _ => norm_nonneg _).trans small
  let := h.nonempty
  refine of_bound (add_nonneg h.nonneg hn) fun {K φ} hp => ?_
  apply (abs_sub_le _ (𝔼 i, φ (v i)) _).trans
  rw [add_comm, mul_add]
  gcongr
  · exact h.bound hp
  · rw [abs_sub_comm, ←Finset.expect_sub_distrib]
    apply (Finset.abs_expect_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left small hp.nonneg)
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun _ _ => hp.abs_le _ _


lemma peel {s : ℝ} {ν : D.Pad s} [Fintype V] [Nonempty V] (u : V → ι → ℝ)
    (eq : ∀ x, 𝔼 i, ν.g (x - u i) = μ.g x) {w : W → ι → ℝ} (h : Sample ν w δ) :
    Sample μ (fun i : V × W => u i.1 + w i.2) δ := by
  let := h.finite
  let := h.nonempty
  let := Fintype.ofFinite W
  refine of_bound h.nonneg fun {K φ} hp => ?_
  rw [μ.peeled ν u eq hp, ←Finset.univ_product_univ, Finset.expect_product,
    ←Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => h.bound (hp.add_left (u i)))

variable [Fintype V]

lemma mean_le (h : Sample μ v δ) : 𝔼 i, ‖v i‖ ≤ D.M + δ := by
  have := (abs_le.mp (h.bound test_norm)).2
  linarith [μ.test_norm_le]

lemma perm {w : W → ι → ℝ} (hv : Sample μ v δ) (hw : Sample μ w ε)
    (sizes : Nat.card V = Nat.card W) :
    ∃ e : V ≃ W, 𝔼 i, ‖v i - w (e i)‖ ≤ δ + ε := by
  let := hw.finite
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at sizes
  simp only [←dist_eq_norm]
  apply assignment v w sizes dist (fun _ _ => dist_nonneg) dist_self dist_triangle
  intro φ hh
  have hp : Test 1 φ := ⟨zero_le_one, by simpa only [one_mul, ←dist_eq_norm]⟩
  linarith [(abs_le.mp (hv.bound hp)).2, (abs_le.mp (hw.bound hp)).1]


lemma translate (h : Sample μ v δ) (z : ι → ℝ) {σ : ℝ} (pos : 0 < σ) :
    ∃ e : V ≃ V, 𝔼 i, min 1 (‖v i + z - v (e i)‖ / σ) ≤ D.tvK * ‖z‖ + 2 * δ / σ := by
  apply assignment (fun i => v i+z) v rfl (fun x y => min 1 (‖x-y‖/σ))
    (fun _ _ => by positivity) (fun _ => by simp)
  · intro x y z'
    rw [←min_add_add_left]
    apply le_min
    · exact (min_le_left ..).trans (le_add_of_nonneg_left (by positivity))
    rw [←min_add_add_right]
    refine le_min ((min_le_left ..).trans (le_add_of_nonneg_right (by positivity))) ?_
    rw [←add_div]
    exact (min_le_right ..).trans (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub ..) pos.le)
  intro φ hφ
  have hp : Test σ⁻¹ φ := by
    refine ⟨by positivity, fun x y => (hφ x y).trans ?_⟩
    rw [div_eq_inv_mul]
    exact min_le_right ..
  have osc (x) : |φ x - φ 0| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(hφ x 0).trans (min_le_left ..), (hφ 0 x).trans (min_le_left ..)⟩
  rw [div_eq_inv_mul]
  linarith [(abs_le.mp (μ.tv_osc hp z osc)).2, (abs_le.mp (h.bound hp)).1,
    (abs_le.mp (h.bound (hp.add_right z))).2]

end Sample
end OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed
