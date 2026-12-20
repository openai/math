module

public import OAI.NumberTheory.RankCircuits.EC.Relief

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable {E : Base} {r s : ℝ} {x y : ℂ}

lemma Clear.mono (h : E.Clear r x) (e : r ≤ s) : E.Clear s x :=
  fun w => (h w).trans (E.allow_mono w e)

lemma TwoWay.mono (h : E.TwoWay r x) (e : r ≤ s) : E.TwoWay s x :=
  ⟨h.ne, h.clear.mono e, h.inv_clear.mono e⟩

lemma twoWay_iff :
    E.TwoWay r x ↔ ∀ w : World, (E.allow w r)⁻¹ ≤ w.v x ∧ w.v x ≤ E.allow w r := by
  constructor
  · intro h w
    refine ⟨?_, h.clear w⟩
    rw [inv_le_comm₀ (E.allow_pos _ _) (w.v.pos h.ne), ← map_inv₀]
    exact h.inv_clear w
  · intro h
    have pos (w : World) : 0 < w.v x :=
      (inv_pos.mpr (E.allow_pos _ _)).trans_le (h w).1
    refine ⟨?_, fun w => (h w).2, fun w => ?_⟩
    · intro hz
      specialize pos (.inf 1)
      simp [hz] at pos
    · rw [map_inv₀, inv_le_comm₀ (pos w) (E.allow_pos _ _)]
      exact (h w).1

lemma TwoWay.unit (h : E.TwoWay r x) {p : Nat.Primes} (hp : p ∉ E.bad)
    (e : ℂ ≃+* Cp p) : ‖e x‖ = 1 := by
  have a := twoWay_iff.mp h (.fin e)
  rw [allow_fin, ite_eq_right hp, inv_one] at a
  exact le_antisymm a.2 a.1

lemma Clear.neg (h : E.Clear r x) : E.Clear r (-x) := by
  intro w; simpa using h w

lemma TwoWay.neg (h : E.TwoWay r x) : E.TwoWay r (-x) := by
  simpa [twoWay_iff] using h

lemma Clear.one (E : Base) : E.Clear 0 1 := by intro w; simp
lemma TwoWay.one (E : Base) : E.TwoWay 0 1 := by simp [twoWay_iff]

lemma Clear.mul (h : E.Clear r x) (g : E.Clear s y) : E.Clear (r+s) (x*y) := by
  intro w
  rw [map_mul, allow_add]
  exact mul_le_mul (h w) (g w) (w.v.nonneg _) (E.allow_pos _ _).le

lemma TwoWay.mul (h : E.TwoWay r x) (g : E.TwoWay s y) : E.TwoWay (r+s) (x*y) :=
  ⟨mul_ne_zero h.ne g.ne, h.clear.mul g.clear, by rw [mul_inv]; exact h.inv_clear.mul g.inv_clear⟩

lemma TwoWay.inv (h : E.TwoWay r x) : E.TwoWay r x⁻¹ :=
  ⟨inv_ne_zero h.ne, h.inv_clear, by simpa using h.clear⟩

lemma TwoWay.div (h : E.TwoWay r x) (g : E.TwoWay s y) : E.TwoWay (r+s) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

lemma Clear.add (h : E.Clear r x) (g : E.Clear r y) : E.Clear (1+r) (x+y) := by
  intro w
  rw [allow_add]
  refine (w.v_add _ _).trans (mul_le_mul ?_ (max_le (h w) (g w))
    ((w.v.nonneg _).trans (le_max_left _ _)) (E.allow_pos _ _).le)
  exact E.loss_le_allow w zero_le_one (by linarith [Real.add_one_le_exp 1])

lemma Clear.pow (h : E.Clear r x) (n : ℕ) : E.Clear (n * r) (x ^ n) := by
  induction n with
  | zero => simpa using Clear.one E
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma TwoWay.pow (h : E.TwoWay r x) (n : ℕ) : E.TwoWay (n * r) (x ^ n) :=
  ⟨pow_ne_zero _ h.ne, h.clear.pow _, by rw [← inv_pow]; exact h.inv_clear.pow _⟩

lemma twoWay_zero_iff : E.TwoWay 0 x ↔ ∀ w : World, w.v x = 1 := by
  simp [twoWay_iff, le_antisymm_iff, and_comm]

lemma twoWay_roots (E : Base) {x : ℂ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    E.TwoWay 0 x := by
  rw [twoWay_zero_iff]
  intro w
  apply (pow_left_inj₀ (w.v.nonneg x) zero_le_one hn).mp
  rw [← map_pow, h, map_one, one_pow]

lemma twoWay_phase (E : Base) (x y) : E.TwoWay 0 (phase x y) := by
  simp [twoWay_zero_iff]

end OAI.NumberTheory.RankCircuits.EC.Base
