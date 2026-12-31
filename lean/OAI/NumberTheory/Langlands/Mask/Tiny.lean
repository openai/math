module
public import OAI.NumberTheory.Langlands.Mask.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The filter of tiny masks

Often we have estimates on each piece of a fine partition,
say with length divided by area. This filter is for the pieces,
not the partitions. We use a variant restricting to positive
area for divided estimates, so as not to require measure
algebras (modulo null pieces).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Mask

open Filter Topology

variable {A : Type*} [GeneralizedBooleanAlgebra A]

/-- The filter of small pieces of Ω. -/
def bits (Ω : A) : Filter A where
  sets := {s | ∀ᶠ p : Finpartition Ω in atBot, ∀ a ∈ p.parts, a ∈ s}
  univ_sets := Eventually.of_forall fun _ _ _ => trivial
  sets_of_superset h hh := Eventually.mono h fun _ hp _ ha => hh (hp _ ha)
  inter_sets h k := ((show ∀ᶠ _p : Finpartition Ω in atBot, _ from h).and k).mono
    fun _ hp _ ha => ⟨hp.1 _ ha,hp.2 _ ha⟩

/-- The filter testing estimates on small pieces locally in Ω. -/
def tiny : Filter A := ⨆ Ω, bits Ω

/-- Restriction to (strictly) positive area. -/
def lit (μ : A → ℝ) (l : Filter A := tiny) : Filter A := l ⊓ 𝓟 {a | 0 < μ a}

variable {P : A → Prop} {μ : A → ℝ} {l : Filter A}

theorem eventually_bits (Ω : A) :
    (∀ᶠ a in bits Ω, P a) ↔ ∀ᶠ p : Finpartition Ω in atBot, ∀ a ∈ p.parts, P a :=
  Iff.rfl

theorem bits_le (Ω : A) : bits Ω ≤ tiny := le_iSup bits Ω

theorem eventually_tiny :
    (∀ᶠ a in tiny, P a) ↔ ∀ Ω, ∀ᶠ a in bits Ω, P a :=
  eventually_iSup

theorem eventually_lit :
    (∀ᶠ a in lit μ l, P a) ↔ ∀ᶠ a in l, 0 < μ a → P a :=
  eventually_inf_principal

theorem lit_pos : ∀ᶠ a in lit μ l, 0 < μ a :=
  eventually_lit.mpr (Eventually.of_forall fun _ => id)

theorem lit_mono (μ : A → ℝ) : Monotone (fun l => lit μ l) :=
  fun _ _ h => inf_le_inf h le_rfl

theorem bits_le_mask (Ω : A) : ∀ᶠ a in bits Ω, a ≤ Ω :=
  (eventually_bits Ω).mpr (Eventually.of_forall fun p _ ha => p.le ha)

/-- Sum the divided limit over a mask to recover the total. -/
theorem Add.tendsto_parts {f : A → ℝ} (h : Add μ) (hn : ∀ a, 0 ≤ μ a)
    (Ω : A) (hz : ∀ a, μ a = 0 → f a = 0)
    {r : ℝ} (ht : Tendsto (fun a => f a / μ a) (lit μ (bits Ω)) (𝓝 r)) :
    Tendsto (fun p : Finpartition Ω => ∑ a ∈ p.parts, f a) atBot (𝓝 (μ Ω * r)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hΩ : 0 < μ Ω + 1 := add_pos_of_nonneg_of_pos (hn Ω) one_pos
  let δ := ε / (μ Ω + 1)
  have hd : 0 < δ := div_pos he hΩ
  filter_upwards [(eventually_bits Ω).mp (eventually_lit.mp
    (Metric.tendsto_nhds.mp ht δ hd))] with p hp
  rw [Real.dist_eq, ← h.sum_parts p, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have : (∑ a ∈ p.parts, δ * μ a) < ε := by
    rw [← Finset.mul_sum, h.sum_parts]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hd).trans_eq (div_mul_cancel₀ _ hΩ.ne')
  apply (Finset.abs_sum_le_sum_abs ..).trans_lt
  apply lt_of_le_of_lt _ this
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hn a).eq_or_lt with h0 | h0
  · simp [hz a h0.symm, ← h0]
  have e := hp a ha h0
  rw [Real.dist_eq, div_sub' h0.ne', abs_div, abs_of_pos h0,
    div_lt_iff₀ h0] at e
  exact e.le

end OAI.NumberTheory.Langlands.Mask
