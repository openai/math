module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite checks for an antitone strip bound

This is the Riemann sum step of the surface argument. A strip whose
height is bounded by antitone target heights at earlier strikes can
be integrated using only finitely many such strike checks at a time.
The unknown mesh size can depend on the checks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Filter intervalIntegral
open scoped Topology


/-- For any finite checks one can find a fine strip whose area is
at least `g`, up to `δ`. The height in each slot, minus `δ`, is bounded
by `A` at all checked strikes at least `δ` before the slot. -/
def StripBound (A : ℝ → ℝ) (B : ℕ) (g : ℝ) : Prop :=
  ∀ S : Finset ℝ, ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∃ v : Fin (2*B*N) → ℝ, 0 < N ∧ (1 : ℝ)/N ≤ δ ∧
      N*(g-δ) ≤ ∑ i, v i ∧
      ∀ i : Fin (2*B*N), ∀ s ∈ S, s + δ ≤ (i.val : ℝ)/N - B → v i ≤ A s + δ


variable {A : ℝ → ℝ} {B : ℕ} {g : ℝ}

private theorem StripBound.withPrimitive (h : StripBound A B g) {F : ℝ → ℝ}
    (cont : Continuous F)
    (lower : ∀ x y s : ℝ, x ≤ y → y ≤ s → (y-x)*A s ≤ F y - F x) :
    g ≤ F B - F (-B) := by
  let net (δ : ℝ) := F (B-3*δ) - F (-B-3*δ) + (2*B+1)*δ
  have lim : Tendsto net (𝓝[>] 0) (𝓝 (F B - F (-B))) := by
    have : Continuous net := by unfold net; fun_prop
    have val : net 0 = F B - F (-B) := by simp [net]
    rw [← val]
    exact this.continuousAt.continuousWithinAt
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  obtain ⟨S,hS⟩ := (isCompact_Icc (a := -(B : ℝ)) (b := B)).elim_finite_subcover
    (fun s => Set.Ioo (s+δ) (s+2*δ)) (fun _ => isOpen_Ioo)
    (fun x _ => Set.mem_iUnion.mpr ⟨x-3*δ/2, by constructor <;> linarith⟩)
  obtain ⟨N,v,hN,fine,area,check⟩ := h S δ hd
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  let t (i : ℕ) := (i : ℝ)/N - B - 3*δ

  have slot (i : Fin (2*B*N)) : v i - δ ≤ N * (F (t (i.1+1)) - F (t i.1)) := by
    have it : (i.1 : ℝ)/N ≤ 2*B := by
      apply (div_le_iff₀ pos).mpr
      exact_mod_cast i.2.le
    have il : 0 ≤ (i.1 : ℝ)/N := by positivity
    obtain ⟨s,hs,hx,hy⟩ := Set.mem_iUnion₂.mp (hS (a := (i.1 : ℝ)/N - B)
      (by constructor <;> linarith))
    apply (sub_le_iff_le_add.mpr (check i s hs hx.le)).trans
    have dt : t (i.1+1) = t i.1 + 1/N := by unfold t; push_cast; ring
    have xy : t i.1 ≤ t (i.1+1) := by rw [dt]; exact le_add_of_nonneg_right (by positivity)
    have ys : t (i.1+1) ≤ s := by rw [dt]; unfold t; linarith
    have hs' := lower _ _ _ xy ys
    rw [show t (i.1+1) - t i.1 = 1/N by linarith, one_div, inv_mul_le_iff₀ pos] at hs'
    exact hs'
  have t0 : t 0 = -B-3*δ := by simp [t]
  have t1 : t (2*B*N) = B-3*δ := by
    unfold t
    push_cast
    rw [mul_div_cancel_right₀ _ pos.ne']
    ring
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slot i)

  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => F (t (i+1)) - F (t i)),
    Finset.sum_range_sub (fun i => F (t i)), t0, t1, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  push_cast at sum
  apply (mul_le_mul_iff_right₀ pos).mp
  dsimp [net]
  linarith only [sum, area]

theorem StripBound.le_integral (h : StripBound A B g) (anti : Antitone A) :
    g ≤ ∫ t in -(B : ℝ)..B, A t := by
  let F (x : ℝ) := ∫ t in -(B : ℝ)..x, A t
  have cont : Continuous F :=
    continuous_primitive (fun _ _ => anti.intervalIntegrable) _
  have lower (x y s : ℝ) (xy : x ≤ y) (ys : y ≤ s) : (y-x)*A s ≤ F y - F x := by
    have add : F x + (∫ t in x..y, A t) = F y :=
      integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable
    rw [← add, add_sub_cancel_left, ← smul_eq_mul, ← integral_const]
    exact integral_mono_on xy intervalIntegrable_const anti.intervalIntegrable
      (fun _ ht => anti (ht.2.trans ys))
  simpa [F] using h.withPrimitive cont lower

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
