module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
import Mathlib.Tactic.Linarith

/-!
# Maximality of pressure from profile bounds

A costed lattice filtration at a place with sharp secants can be recovered
from inclusions in its jet flags. This variant needs no additive/differential
spectra and is convenient directly on windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

/-- Discrete secant comparison by repeated halving. -/
lemma diff_nonpos_of_diff_mul {f r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ (y - x) * (r y - r x)) :
    f b ≤ f a := by
  have main (n : ℕ) : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      2 ^ n * (f y - f x) ≤ (y - x) * (r y - r x) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro x y hx he hy
      have xm : x ≤ (x + y)/2 := by linarith
      have my : (x + y)/2 ≤ y := by linarith
      rw [pow_succ]
      linarith only [ih _ _ hx xm (my.trans hy), ih _ _ (hx.trans xm) my hy]
  by_contra! hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((b - a) * (r b - r a)) / (f b - f a)) one_lt_two
  exact (main n a b le_rfl hab le_rfl).not_gt ((div_lt_iff₀ (by linarith)).mp hn)

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]

/-- Recover containment at the top of the horizon from sharp growth at every
price and containment at the bottom. In applications `hadd` follows from
common containment in a jet slice whose whole tail rank is bounded by `r s`.
-/
lemma le_plate_of_tailLE {D : ℝ → α} {r : ℝ → ℝ} {a b : ℝ} {X : α} (hab : a ≤ b)
    (hdown : ∀ s t, a ≤ s → s ≤ t → t ≤ b → lower (t - s) (D t) ≤ D s)
    (hgrow : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (t - s) * r s ≤ gap (D t) ⊥ - gap (D s) ⊥)
    (ha : lower (b - a) X ≤ D a)
    (hadd : ∀ s ∈ Icc a b, TailLE (lower (b - s) X ⊔ D s) ⊥ (r s)) :
    X ≤ D b := by
  let f s := gap (lower (b - s) X ⊔ D s) ⊥ - gap (D s) ⊥
  have fb : f b ≤ f a := by
    apply diff_nonpos_of_diff_mul (r := r) hab
    intro s t hs h ht
    rcases h.eq_or_lt with rfl | h
    · simp
    have h₁ : lower (t - s) (lower (b - t) X ⊔ D t) ≤ lower (b - s) X ⊔ D s := by
      rw [lower_sup, ← lower_add (by linarith) (by linarith), show t - s + (b - t) = b - s by ring]
      exact sup_le_sup le_rfl (hdown _ _ hs h.le ht)
    have hg := hadd t ⟨hs.trans h.le, ht⟩ (t - s) (by linarith)
    rw [clip] at hg
    unfold f
    linarith only [hgrow _ _ hs h.le ht, gap_mono_left h₁ ⊥, hg]
  dsimp only [f] at fb
  rw [sup_eq_right.mpr ha, sub_self, sub_self, lower_zero, gap_eq, gap_eq,
    sup_bot_eq, sup_bot_eq, sub_sub_sub_cancel_right, ← gap_eq] at fb
  exact gap_nonpos.mp fb

end OAI.NumberTheory.Langlands.LatticeModifications

