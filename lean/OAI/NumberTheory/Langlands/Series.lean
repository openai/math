module

public import OAI.NumberTheory.Langlands.PTensor.NuclearBasic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summable expansion with cost arbitrarily close to the norm
-/

namespace OAI.NumberTheory.Langlands

private lemma exists_budget {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ a < r 0 ∧ Summable r ∧ ∑' n, r n < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between h
  let δ := (b - c) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  let r : ℕ → ℝ := fun
    | 0 => c
    | n + 1 => δ * (1 / 2) ^ n
  have hr : HasSum r (δ * 2 + c) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [r] using hasSum_geometric_two.mul_left δ
  refine ⟨r, ?_, hac, hr.summable, ?_⟩
  · rintro (_ | n)
    · exact ha.trans_lt hac
    · simp only [r]; positivity
  · rw [hr.tsum_eq]; unfold δ; linarith

/-- If finite sums of atoms with cost below budget approximate any vector of norm below budget,
then every vector of norm below budget has a series decomposition with cost below budget.
Here we require nonempty approximating lists for convenience on indexing the series. -/
public lemma exists_series_of_approx {α X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {atom : α → X} {cost : α → ℝ} (h : ∀ a, ‖atom a‖ ≤ cost a)
    (H : ∀ x : X, ∀ b, ‖x‖ < b → ∀ ε > 0,
      ∃ (n : ℕ) (A : Fin (n + 1) → α), ∑ i, cost (A i) < b ∧ ‖x - ∑ i, atom (A i)‖ < ε)
    {x : X} {b : ℝ} (hb : ‖x‖ < b) :
    ∃ a : ℕ → α, HasSum (atom ∘ a) x ∧ Summable (cost ∘ a) ∧ ∑' i, cost (a i) < b := by
  obtain ⟨r, hr, hx, hs, ht⟩ := exists_budget (norm_nonneg _) hb
  choose n A hc he using fun k (y : {y : X // ‖y‖ < r k}) =>
    H y (r k) y.property _ (hr (k + 1))
  let U (k : ℕ) := {y : X // ‖y‖ < r k}
  let u : ∀ k, U k := Nat.rec ⟨x, hx⟩ fun k y => ⟨y.1 - ∑ i, atom (A k y i), he k y⟩
  let v : ℕ → X := fun k => (u k).1
  have hv : Summable v := hs.of_norm_bounded fun k => (u k).2.le
  let I (k : ℕ) := Fin (n k (u k) + 1)
  let a : (Σ k, I k) → α := fun p => A p.1 (u p.1) p.2
  have hn : ∀ p, 0 ≤ cost (a p) := fun p => (norm_nonneg _).trans (h _)
  have hc' (k : ℕ) : ∑' i : I k, cost (a ⟨k, i⟩) ≤ r k := by
    rw [tsum_fintype]; exact (hc k _).le
  have hsc : Summable fun k => ∑' i : I k, cost (a ⟨k, i⟩) :=
    hs.of_nonneg_of_le (fun k => tsum_nonneg fun _ => hn _) hc'
  have hsa : Summable (cost ∘ a) :=
    (summable_sigma_of_nonneg hn).mpr ⟨fun _ => (hasSum_fintype _).summable, hsc⟩
  have ht' : ∑' p, cost (a p) < b :=
    (hsa.tsum_sigma.trans_le (hsc.tsum_le_tsum hc' hs)).trans_lt ht
  have hsum : HasSum (atom ∘ a) x := by
    have hs' : Summable (atom ∘ a) := hsa.of_norm_bounded fun _ => h _
    convert hs'.hasSum
    rw [hs'.tsum_sigma]
    have he' (k : ℕ) : ∑' i : I k, atom (a ⟨k, i⟩) = v k - v (k + 1) := by
      rw [tsum_fintype]; exact (sub_sub_cancel _ _).symm
    simp only [Function.comp_apply, he']
    rw [hv.tsum_sub ((summable_nat_add_iff 1).mpr hv), hv.tsum_eq_zero_add, add_sub_cancel_right]
    rfl
  have : Infinite (Σ k, I k) :=
    Infinite.of_injective (fun k => ⟨k, 0⟩) (fun _ _ he => congrArg Sigma.fst he)
  obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ Σ k, I k))
  exact ⟨a ∘ e, e.hasSum_iff.mpr hsum, e.summable_iff.mpr hsa, (e.tsum_eq _).trans_lt ht'⟩

namespace PTensor

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

public lemma exists_approx (t : E ⊗π[𝕜] F) {b : ℝ} (hb : ‖t‖ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin (n + 1) → E) (y : Fin (n + 1) → F),
      ∑ i, ‖x i‖ * ‖y i‖ < b ∧ ‖t - ∑ i, x i ⊗πₜ[𝕜] y i‖ < ε := by
  obtain ⟨s, hs⟩ := (denseRange_ofTensor 𝕜 E F).exists_dist_lt t
    (lt_min (sub_pos.mpr hb) hε)
  have hs' : ‖ofTensor s‖ < b :=
    calc
      _ ≤ ‖t‖ + dist t (ofTensor s) := by
        simpa using (dist_triangle (0 : E ⊗π[𝕜] F) t (ofTensor s))
      _ < b := by linarith [(lt_min_iff.mp hs).1]
  rw [norm_ofTensor] at hs'
  obtain ⟨_, ⟨n, x, y, rfl, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (costs_nonempty _) hs'
  refine ⟨n, Fin.cons 0 x, Fin.cons 0 y, ?_, ?_⟩
  · simpa [Fin.sum_univ_succ]
  · simpa [Fin.sum_univ_succ, dist_eq_norm] using (lt_min_iff.mp hs).2

/-- Expansion by an absolutely convergent series of pure tensors with cost below `b`. -/
public lemma exists_series (t : E ⊗π[𝕜] F) {b : ℝ} (hb : ‖t‖ < b) :
    ∃ (x : ℕ → E) (y : ℕ → F), HasSum (fun i => x i ⊗πₜ[𝕜] y i) t ∧
      Summable (fun i => ‖x i‖ * ‖y i‖) ∧ ∑' i, ‖x i‖ * ‖y i‖ < b := by
  have H (t : E ⊗π[𝕜] F) b (hb : ‖t‖ < b) ε (hε : 0 < ε) :
      ∃ (n : ℕ) (a : Fin (n + 1) → E × F), ∑ i, ‖(a i).1‖ * ‖(a i).2‖ < b ∧
        ‖t - ∑ i, (a i).1 ⊗πₜ[𝕜] (a i).2‖ < ε := by
    obtain ⟨n, x, y, h⟩ := exists_approx t hb hε
    exact ⟨n, fun i => (x i, y i), h⟩
  obtain ⟨a, h⟩ := exists_series_of_approx
    (atom := fun p : E × F => p.1 ⊗πₜ[𝕜] p.2)
    (cost := fun p => ‖p.1‖ * ‖p.2‖)
    (fun _ => norm_tmul_le _ _ _) H hb
  exact ⟨_, _, h⟩

end PTensor
end OAI.NumberTheory.Langlands
