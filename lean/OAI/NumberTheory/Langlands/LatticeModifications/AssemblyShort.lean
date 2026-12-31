module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sum
public import OAI.NumberTheory.Langlands.LatticeModifications.Existence
public import OAI.NumberTheory.Langlands.Tau

/-!
# Capturing mass by shadows

We often have a resolution D of a sufficiently short displacement
test. Vanishing on a strip of the kernel mask implies membership
in D. If D has a big derivative (cost drop under one more short
shift), all later subdivisions have large image. See Proposition assembly:pressure. We use discrete steps
even in a real-indexed system, running an integral number of steps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [Tau C] {V X : C}

/-- Colength drop of S under depth pull, nonincreasing in S. -/
@[expose] def drop (c : ℝ) (S : Sb V) : ℝ :=
  gap ⊤ S - gap ⊤ ((tau c V).pull S)

theorem drop_anti (c : ℝ) : Antitone (drop (V := V) c) := by
  intro S T h
  unfold drop
  simp only [← Mor.gap_gc]
  simp only [gap_eq, top_sup_eq, sub_sub_sub_cancel_right]
  exact sub_le_sub_left (rk_mono (sup_le_sup le_rfl h)) _

theorem short (f : Mor V X) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (S : Sb V)
    (h : (tau (n * c) V ≫ₐ f).ker ≤ S) :
    n * drop c S ≤ (len C).rk f := by
  induction n generalizing f with
  | zero => simpa using (len C).rk_nonneg f
  | succ n ih =>
      have k : f.ker ≤ S := by rw [tau_nat] at h; exact (f.ker_le_seq _).trans h
      rw [Nat.cast_succ, add_mul, one_mul, tau_add (by positivity) hc, Mor.seq_assoc] at h
      have g (g : Mor V X) : gap ⊤ g.ker = (len C).rk g := by
        rw [← Mor.pull_bot, ← Mor.gap_gc, Mor.push_top, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
        rfl
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (add_le_add (ih _ h) (drop_anti c k)).trans ?_
      rw [drop, ← Mor.ker_seq, g, g, add_sub_cancel]

variable {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M} {K : M → Sb V} {μ : M → ℝ}

theorem Resolves.lower {D : M → Sb V} (hD : Resolves D)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (h : ∀ i, (tau (n * c) V).pull (K i) ≤ D i)
    (k : Antitone K) {p q : Finpartition Ω} (hqp : q ≤ p) :
    n * (∑ i ∈ p.parts, drop c (D i)) ≤ (len C).rk (Stage.refineMap k hqp) := by
  rw [Stage.rk_refine, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => short _ hc n _ ?_
  simpa only [inf_eq_right.mpr (p.le hi)] using
    hD.ker_send h ((Mask.decides_part hi).mono hqp)

theorem MaskBound.captures (k : MaskBound K μ)
    (h : ∀ ε > 0, ∃ (D : M → Sb V) (c : ℝ) (n : ℕ) (p : Finpartition Ω),
      Resolves D ∧ 0 ≤ c ∧ (∀ i, (tau (n * c) V).pull (K i) ≤ D i) ∧
      μ Ω - ε ≤ n * ∑ i ∈ p.parts, drop c (D i)) :
    Captures Ω K μ where
  toMaskBound := k
  rich ε he := by
    obtain ⟨D,c,n,p,hD,hc,h',hm⟩ := h ε he
    exact ⟨p, fun _ hqp => hm.trans (hD.lower hc n h' k.anti hqp)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
