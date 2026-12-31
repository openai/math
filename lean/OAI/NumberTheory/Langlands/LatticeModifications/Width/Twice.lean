module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Width.Refinement.Refine
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Assignment

/-!
# The twice matching
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open scoped BigOperators
open MeasureTheory

variable {ι : Type} [Fintype ι]

theorem approx_test (ψ : (ι → ℝ) → ℝ) {b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, ψ x - ψ y ≤ b + K * ‖x - y‖) :
    ∃ χ, Test K χ ∧ ∀ x, ψ x - b ≤ χ x ∧ χ x ≤ ψ x := by
  let f x y := ψ y + K * ‖x - y‖
  let χ x := ⨅ y, f x y
  have lower x y : ψ x - b ≤ f x y := by unfold f; linarith [h x y]
  have upper x y : χ x ≤ f x y :=
    ciInf_le ⟨_, Set.forall_mem_range.mpr (lower x)⟩ y
  refine ⟨χ, ⟨hK, fun x y => ?_⟩, fun x =>
    ⟨le_ciInf (lower x), by simpa [f] using upper x x⟩⟩
  rw [sub_le_comm]
  refine le_ciInf fun z => ?_
  rw [sub_le_iff_le_add]
  apply (upper x z).trans
  unfold f
  linarith [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x y z) hK]

namespace Seed

def twiceK (D : Seed ι) : ℝ := 2 + 6 * D.tvK + Fintype.card ι

variable [DecidableEq ι] {D : Seed ι} {r s : ℝ}

lemma test_avg (R : Refinement) {φ : (ι → ℝ) → ℝ} {K}
    (h : Test K φ) : Test K (R.avg φ) where
  nonneg := h.nonneg
  bound x y := by
    unfold Refinement.avg
    rw [←Finset.expect_sub_distrib]
    exact Finset.expect_le Finset.univ_nonempty fun i _ => (h.add_left _).bound x y

/-- Compare on the underlying laws using replacement test `χ`. -/
lemma law_compare (R : Refinement) (μ : D.Pad r) (ν : D.Pad s)
    (eq : ∀ x, 𝔼 i, ν.g (x - R.u i) = μ.g x)
    {φ χ : (ι → ℝ) → ℝ} {K L : ℝ} (hφ : Test K φ) (hχ : Test L χ)
    (le : ∀ x, R.avg φ x - R.b ≤ χ x)
    (osc : ∀ x, |χ x - χ 0| ≤ 3)
    (ht : R.τ ≤ R.b) (z) (hz : ‖z‖ ≤ R.b) :
    μ.test φ ≤ μ.test (fun x => χ (x+z)) + (1 + 6 * D.tvK) * R.b := by
  have peelAvg : μ.test φ = ν.test (R.avg φ) := by
    rw [μ.peeled ν R.u eq hφ]
    unfold Pad.test Refinement.avg
    rw [←integral_expect (fun i => ν.integrable_test (hφ.add_left (R.u i)))]
    simp only [Finset.expect_mul]
  have first : μ.test φ - R.b ≤ ν.test χ := by
    have hav := test_avg R hφ
    have ht' : Test K (fun x => R.avg φ x - R.b) :=
      ⟨hav.nonneg, by simpa using hav.bound⟩
    rw [peelAvg, ←ν.test_sub_const hav]
    exact integral_mono (ν.integrable_test ht') (ν.integrable_test hχ)
      fun x => mul_le_mul_of_nonneg_right (le x) (ν.nonneg x)
  suffices ν.test χ - 6 * D.tvK * R.b ≤ μ.test (fun x => χ (x+z)) by linarith
  rw [μ.peeled ν R.u eq (hχ.add_right z)]
  apply Finset.le_expect Finset.univ_nonempty
  intro i _
  simp_rw [add_comm (R.u i), add_assoc]
  have : 3 * D.tvK * ‖R.u i + z‖ ≤ 3 * D.tvK * (R.b + R.b) :=
    mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
      (add_le_add ((R.norm_u i).trans ht) hz)) (by have := D.tvK_pos; positivity)
  linarith [(abs_le.mp (ν.tv_osc hχ (R.u i + z) osc)).1]

variable {V W : Type} [Fintype V] [Fintype W] {μ : D.Pad r}
variable {v : V → ι → ℝ} {w : W → ι → ℝ}

/-- Metric assignment. -/
theorem twice_match (R : Refinement) (ht : R.τ ≤ R.b) (hb : R.b ≤ 1)
    (ν : D.Pad s) (eq : ∀ x, 𝔼 i, ν.g (x - R.u i) = μ.g x)
    (hv : Sample μ v R.g) (hw : Sample μ w (R.τ * R.b))
    (sizes : Fintype.card V = Fintype.card (W × (ι → Fin R.n)))
    (z) (hz : ‖z‖ ≤ R.b) :
    ∃ e : V ≃ W × (ι → Fin R.n),
      (𝔼 i, R.d (v i) (w (e i).1 + (z + R.u (e i).2))) ≤ D.twiceK * R.b := by
  apply assignment v (fun j => w j.1 + (z + R.u j.2)) sizes R.d
    R.d_nonneg R.d_self R.triangle
  intro φ hφ
  have test : Test (R.b / R.g) φ :=
    ⟨(div_pos R.hb R.hg).le, fun x y => (hφ x y).trans (R.d_norm x y)⟩
  obtain ⟨χ,hχ,approx⟩ := approx_test (R.avg φ)
    (by have := R.ht; positivity : (0:ℝ) ≤ Fintype.card ι / R.τ)
    (fun x y => (R.near hφ x y).trans (add_le_add_right (min_le_right ..) _))
  have osc x y : χ x - χ y ≤ 3 := by
    have : R.avg φ x - R.avg φ y ≤ R.b + 1 :=
      (R.near hφ x y).trans (add_le_add_right (min_le_left ..) _)
    linarith [(approx x).2, (approx y).1]
  have laws := law_compare R μ ν eq test hχ (fun x => (approx x).1)
    (fun x => abs_sub_le_iff.mpr ⟨osc x 0, osc 0 x⟩) ht z hz
  have fine := (abs_le.mp (hv.bound test)).2
  have coarse := (abs_le.mp (hw.bound (hχ.add_right z))).1
  rw [div_mul_cancel₀ _ R.hg.ne'] at fine
  rw [←mul_assoc, div_mul_cancel₀ _ R.ht.ne'] at coarse
  trans (𝔼 i, χ (w i + z)) + D.twiceK * R.b
  · unfold twiceK
    linarith
  rw [←Finset.univ_product_univ, Finset.expect_product]
  apply add_le_add_left
  apply Finset.expect_le_expect
  intro i _
  apply (approx _).2.trans
  simp only [Refinement.avg, ←add_assoc, add_comm (R.u _) (w i+z)]

  exact le_rfl

theorem twice (R : Refinement) (ht : R.τ ≤ R.b) (hb : R.b ≤ 1)
    (ν : D.Pad s) (eq : ∀ x, 𝔼 i, ν.g (x - R.u i) = μ.g x)
    (hv : Sample μ v R.g) (hw : Sample μ w (R.τ * R.b))
    (sizes : Nat.card V = Nat.card (W × (ι → Fin R.n)))
    (z) (hz : ‖z‖ ≤ R.b)
    {C : ℝ} (high : D.twiceK + 5 + 2 * |D.M| ≤ C) :
    ∃ (e : V ≃ W × (ι → Fin R.n)) (J : V → ι → ℤ),
      (𝔼 i, ‖v i - (w (e i).1 + (z + R.u (e i).2) + R.period (J i))‖ ≤ C * R.g) ∧
      (𝔼 i, Refinement.charge (J i) ≤ C * R.b) ∧
      R.τ * (𝔼 i, ‖J i‖) ≤ C := by
  let := hv.nonempty
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at sizes
  obtain ⟨e,h⟩ := twice_match R ht hb ν eq hv hw sizes z hz
  let y i := w (e i).1 + (z + R.u (e i).2)
  choose J hj using fun i => R.approx (v i) (y i)
  let rem i := ‖v i - (y i + R.period (J i))‖
  have cost := Finset.expect_le_expect (s := Finset.univ) fun i _ => (hj i).le
  rw [Finset.expect_add_distrib, Fintype.expect_const] at cost
  have bound : (𝔼 i, ((R.b/R.g) * rem i + Refinement.charge (J i))) ≤
      (D.twiceK + 1) * R.b := cost.trans (by rw [add_mul, one_mul]; exact add_le_add_left h _)
  rw [Finset.expect_add_distrib, ←Finset.mul_expect] at bound
  have p := div_pos R.hb R.hg
  have hr : 𝔼 i, rem i ≤ (D.twiceK + 1) * R.g := by
    rw [←mul_le_mul_iff_right₀ p, mul_left_comm _ (_ + 1), div_mul_cancel₀ _ R.hg.ne']
    exact (le_add_of_nonneg_right
      (Finset.expect_nonneg fun i _ => Refinement.charge_nonneg (J i))).trans bound
  have big : D.twiceK + 1 ≤ C := by linarith [abs_nonneg D.M]
  refine ⟨e, J, hr.trans (mul_le_mul_of_nonneg_right big R.hg.le), ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right big R.hb.le)
    exact (le_add_of_nonneg_left (mul_nonneg p.le
      (Finset.expect_nonneg fun _ _ => norm_nonneg _))).trans bound
  rw [Finset.mul_expect]
  trans 𝔼 i, (‖v i‖ + (‖w (e i).1‖ + 2) + rem i)
  · apply Finset.expect_le_expect
    intro i _
    apply (R.norm_period _).trans
    unfold rem
    have hy : ‖y i‖ ≤ ‖w (e i).1‖ + 2 := by
      unfold y
      apply (norm_add_le ..).trans
      apply add_le_add_right
      apply (norm_add_le ..).trans
      linarith [R.norm_u (e i).2]
    set z' := y i + R.period (J i)
    calc
      _ = ‖z' - y i‖ := by simp [z']
      _ ≤ ‖z' - v i‖ + ‖v i - y i‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by rw [norm_sub_rev z' (v i)]; linarith [norm_sub_le (v i) (y i)]
  have hg : R.g ≤ 1 := le_trans (b := R.τ) (by
    rw [R.eqn]
    exact le_mul_of_one_le_right R.hg.le (by exact_mod_cast R.hn)) (ht.trans hb)
  have hr' : 𝔼 i, rem i ≤ D.twiceK + 1 := hr.trans (mul_le_of_le_one_right
    (by have := D.tvK_pos; unfold twiceK; positivity) hg)
  have hw' : 𝔼 i, ‖w (e i).1‖ ≤ D.M + 1 := by
    rw [Fintype.expect_equiv e _ (fun j => ‖w j.1‖) (fun i => rfl), ←Finset.univ_product_univ,
      Finset.expect_product]
    simp only [Fintype.expect_const]
    exact hw.mean_le.trans (add_le_add_right
      ((mul_le_of_le_one_right R.ht.le hb).trans (ht.trans hb)) _)
  simp only [Finset.expect_add_distrib, Fintype.expect_const]
  linarith [hv.mean_le, le_abs_self D.M]

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications.Width
