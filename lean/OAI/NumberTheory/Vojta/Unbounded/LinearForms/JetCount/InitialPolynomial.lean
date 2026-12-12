module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# An initial nonzero Witt polynomial

Regularity of both frame pullback and share substitution implies
divisibility with all patterns. Use counting to impose these tests.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}

/-- Large total weight in row i after share substitution ... -/
lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j,0)) : (0:ℝ) ≤ _)]

variable [DecidableEq α] [Fact p.Prime]

/-- ... forces a large base exponent. -/
lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]

@[expose] public def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)

variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}

lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k:=E+(m+1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ

def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)

public theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1)*D < L * B)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E:=E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _|⟨i,r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _|⟨i,r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
