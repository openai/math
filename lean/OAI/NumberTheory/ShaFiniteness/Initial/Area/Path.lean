module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Advancing under tangent bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open Filter

/-- If states (time, value) can advance by arbitrary steps earning at
least `g` per unit time at the start of the step, and **increments**
of `b` are capped at rate `g` at the end, states can advance at least
along the graph of `b`. This is just the finite-mesh argument. -/
theorem advance {P : ℝ → ℝ → Prop} {b g : ℝ → ℝ}
    (hclose : ∀ {t x}, (∀ ε > (0:ℝ), P t (x-ε)) → P t x)
    (hstep : ∀ {s x t y}, 0 ≤ s → P s x → s ≤ t → y ≤ x+(t-s)*g s → P t y)
    (hb : ∀ s t, 0 ≤ s → s ≤ t → b t ≤ b s + (t-s)*g t)
    {s x t} (hs : 0 ≤ s) (hp : P s x) (ht : s ≤ t) :
    P t (x+(b t - b s)) := by
  refine hclose fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((t-s)*(g t-g s)/ε))
  obtain ⟨hn,hd⟩ := max_lt_iff.mp hn
  let d := (t-s)/n
  have d₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht) hn.le
  have de : d*(g t-g s) < ε := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hn, mul_comm ε,
      ← div_lt_iff₀ hε]
  let z (i : ℕ) := s+i*d
  have last : z n = t := by simp [z,d,mul_div_cancel₀ _ hn.ne']
  have chain (i) : P (z i) (x+(b (z i)-b s)-d*(g (z i)-g s)) := by
    induction i with
    | zero => simpa [z]
    | succ i ih =>
      have hz : 0 ≤ z i := add_nonneg hs (mul_nonneg (by positivity) d₀)
      have e : z (i+1)-z i = d := by simp only [z]; push_cast; ring
      have hi : z i ≤ z (i+1) := by linarith
      refine hstep hz ih hi ?_
      have k := hb _ _ hz hi
      rw [e] at k ⊢
      linarith
  have endp := chain n
  rw [last] at endp
  exact hstep (hs.trans ht) endp le_rfl (by linarith)

/-- The reachable values fill the lower graph of any profile with
the right slopes, initial value, and eventual upper bound on reach. -/
theorem path_iff {P : ℝ → ℝ → Prop} {b g : ℝ → ℝ}
    (hclose : ∀ {t x}, (∀ ε > (0:ℝ), P t (x-ε)) → P t x)
    (hstart : P 0 (b 0))
    (hstep : ∀ {s x t y}, 0 ≤ s → P s x → s ≤ t → y ≤ x+(t-s)*g s → P t y)
    (hb : ∀ s t, 0 ≤ s → s ≤ t → b t ≤ b s + (t-s)*g t)
    (hfinal : ∀ᶠ t in atTop, ∀ x, P t x → x ≤ b t)
    {s x} (hs : 0 ≤ s) :
    P s x ↔ x ≤ b s := by
  constructor
  · intro hx
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop s).and hfinal).exists
    linarith [hu _ (advance hclose hstep hb hs hx ht)]
  · intro hx
    exact hstep hs (advance hclose hstep hb le_rfl hstart hs) le_rfl (by linarith)

end OAI.NumberTheory.ShaFiniteness.Area
