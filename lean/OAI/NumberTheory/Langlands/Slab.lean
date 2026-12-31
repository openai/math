module

public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Subdivision for score bins

We use an induction principle to prove estimates on a slab by
subdividing it arbitrarily finely (on any fixed compact), using
only binary subdivision in the induction hypothesis.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Interval with extended-real endpoints. Used for bins of scores. -/
@[ext] structure Slab where
  a : EReal
  b : EReal
  le : a ≤ b

namespace Slab

/-- The (real) half-open bin. -/
def bin (s : Slab) : Set ℝ := {x | s.a ≤ x ∧ ↑x < s.b}

def whole : Slab := ⟨⊥, ⊤, bot_le⟩

@[simp] theorem whole_a : whole.a = ⊥ := rfl
@[simp] theorem whole_b : whole.b = ⊤ := rfl
@[simp] theorem bin_whole : whole.bin = Set.univ := by simp [bin]

def concat (s t : Slab) (h : s.b = t.a) : Slab :=
  ⟨s.a, t.b, s.le.trans (h.le.trans t.le)⟩

@[simp] theorem concat_a (s t) (h) : (concat s t h).a = s.a := rfl
@[simp] theorem concat_b (s t) (h) : (concat s t h).b = t.b := rfl

/-- A quantity on the slab obtained from total values on upper half-lines. -/
def diff (s : Slab) (f : EReal → ℝ) : ℝ := f s.a - f s.b

@[simp] theorem diff_concat (s t) (h) (f) :
    (concat s t h).diff f = s.diff f + t.diff f := by
  simp only [diff, concat_a, concat_b, h, sub_add_sub_cancel]

def Narrow (s : Slab) (ε : ℝ) : Prop := ∃ y : ℝ, ↑y ≤ s.a ∧ s.b ≤ ↑(y + ε)

def Outer (s : Slab) (K : ℝ) : Prop := s.b ≤ ↑(-K) ∨ ↑K ≤ s.a

theorem Outer.le_abs {s : Slab} {K : ℝ} (h : s.Outer K) {x} (hx : x ∈ s.bin) :
    K ≤ |x| := by
  rcases h with h|h
  · exact (le_neg.mpr (EReal.coe_le_coe_iff.mp (hx.2.le.trans h))).trans (neg_le_abs x)
  · exact (EReal.coe_le_coe_iff.mp (h.trans hx.1)).trans (le_abs_self x)

/-- Fine subdivision with arbitrary cutoff. -/
theorem induction_fine {p : Slab → Prop} {ε : ℝ} (hε : 0 < ε) (K : ℝ)
    (small : ∀ s, Narrow s ε ∨ Outer s K → p s)
    (add : ∀ s t (h : s.b = t.a), p s → p t → p (concat s t h))
    (s : Slab) : p s := by
  -- No infinite endpoints.
  have main (x y : ℝ) (h : (x : EReal) ≤ y) : p ⟨_, _, h⟩ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / ε)
    rw [div_lt_iff₀ hε] at hn
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hn
      exact False.elim (not_le_of_gt (sub_neg.mp hn) (EReal.coe_le_coe_iff.mp h))
    | succ n ih =>
      by_cases hxy : y ≤ x + ε
      · exact small _ (Or.inl ⟨x, le_rfl, EReal.coe_le_coe_iff.mpr hxy⟩)
      have ha : (x : EReal) ≤ ↑(x + ε) :=
        EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right hε.le)
      have hb : (↑(x + ε) : EReal) ≤ y := EReal.coe_le_coe_iff.mpr (le_of_not_ge hxy)
      refine add ⟨_, _, ha⟩ ⟨_, _, hb⟩ rfl (small _ (Or.inl ⟨x, le_rfl, le_rfl⟩)) ?_
      apply ih _ _
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      linarith
  -- First allow either bottom or top on the left.
  have left (a : EReal) (y : ℝ) (h : a ≤ y) : p ⟨_, _, h⟩ := by
    induction a with
    | top => exact (not_le_of_gt (EReal.coe_lt_top _) h).elim
    | coe => exact main _ _ h
    | bot =>
      let x := min (-K) y
      have hx : (x : EReal) ≤ y := EReal.coe_le_coe_iff.mpr (min_le_right _ _)
      refine add ⟨⊥, x, bot_le⟩ ⟨_, _, hx⟩ rfl ?_ (main _ _ _)
      exact small _ (.inr (.inl (EReal.coe_le_coe_iff.mpr (min_le_left _ _))))
  obtain ⟨a, b, h⟩ := s
  induction b with
  | bot => exact small _ (.inr (.inl bot_le))
  | coe => exact left _ _ h
  | top =>
    rcases le_total a (K : EReal) with hk | hk
    · exact add ⟨_, _, hk⟩ ⟨K, ⊤, le_top⟩ rfl (left _ _ _) (small _ (.inr (.inr le_rfl)))
    · exact small _ (.inr (.inr hk))

end Slab
end OAI.NumberTheory.Langlands
