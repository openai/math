module

public import Mathlib.Algebra.Order.Ring.Nat

/-! # Crude polynomial bounds -/

@[expose] public section

namespace SAV.Polar

/-- Growth bound convenient for recording polynomial dependence. -/
def Growth (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, f d ≤ (d + 2) ^ C

namespace Growth

variable {f g : ℕ → ℕ}

lemma id : Growth fun d => d :=
  ⟨1, fun d => by rw [pow_one]; exact Nat.le_add_right ..⟩

lemma const (n : ℕ) : Growth fun _ => n :=
  ⟨n, fun d => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma add (hf : Growth f) (hg : Growth g) : Growth fun d => f d + g d := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun d => ?_⟩
  have hfa : f d ≤ (d + 2) ^ max a b :=
    (ha d).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have hgb : g d ≤ (d + 2) ^ max a b :=
    (hb d).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  rw [pow_succ, Nat.mul_add, Nat.mul_two]
  exact (Nat.add_le_add hfa hgb).trans (Nat.le_add_left ..)

lemma mul (hf : Growth f) (hg : Growth g) : Growth fun d => f d * g d := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun d => by rw [pow_add]; exact Nat.mul_le_mul (ha d) (hb d)⟩

lemma pow (hf : Growth f) (n : ℕ) : Growth fun d => f d ^ n := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha d) n⟩

end Growth
end SAV.Polar
