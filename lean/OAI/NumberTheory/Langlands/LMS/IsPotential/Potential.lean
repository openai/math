module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness lemma for mixed gap potentials

Given V : ℝ×ℝ→ℝ, a splitting V=g+h into nonnegative summands, with g convex
along the first coordinate and h convex along the second, sharing a
nonpositive derivative (or subgradient) along these respective coordinates.
If V vanishes along positive diagonals at infinity, the splitting is unique.

This is a way of inverting an integral transform
`V(a,b)=∫_{t≥0} f(a + t,b) + ∫_{t≥0} f(a,b + t)`
with f nonnegative continuous decreasing. Here f is the negative
subgradient. We use simple finite differences and a diagonal
telescoping estimate. Application: deriving convolution of displacements
from d₂ metric identities via modularity in LMS (P1, P7).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Filter Topology

/-- Split V into potentials with common negative subgradient f. -/
structure IsPotential (V g h f : ℝ → ℝ → ℝ) : Prop where
  g_nonneg (a b) : 0 ≤ g a b
  h_nonneg (a b) : 0 ≤ h a b
  f_nonneg (a b) : 0 ≤ f a b
  add (a b) : g a b + h a b = V a b
  hor (a b s) : g a b - g s b ≤ (s - a) * f a b
  ver (a b t) : h a b - h a t ≤ (t - b) * f a b

namespace IsPotential

variable {V g h f g' h' f' : ℝ → ℝ → ℝ}

private theorem step (p : IsPotential V g h f) (q : IsPotential V g' h' f')
    (a b d : ℝ) :
    g a b - d * f a b - g' a b ≤
      g (a + d) (b + d) - d * f (a + d) (b + d) - g' (a + d) (b + d) := by
  -- Compare increments: horizontal then vertical.
  linear_combination
    p.hor a b (a + d) + p.ver (a + d) (b + d) b +
    q.hor (a + d) b a + q.ver (a + d) b (b + d) -
    p.add (a + d) (b + d) + p.add (a + d) b + q.add (a + d) (b + d) - q.add (a + d) b

private theorem le_eps (p : IsPotential V g h f) (q : IsPotential V g' h' f')
    (hV : ∀ a b, Tendsto (fun t => V (a + t) (b + t)) atTop (𝓝 0))
    (a b : ℝ) {d : ℝ} (hd : 0 < d) : g a b - d * f a b - g' a b ≤ 0 := by
  let u (s t) := g s t - d * f s t - g' s t
  have iter (n : ℕ) : u a b ≤ u (a + n * d) (b + n * d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc a, ← add_assoc b]
      exact ih.trans (p.step q ..)
  have aux (s t) : u s t ≤ V s t := calc
    _ ≤ g s t := (sub_le_self _ (q.g_nonneg ..)).trans
      (sub_le_self _ (mul_nonneg hd.le (p.f_nonneg ..)))
    _ ≤ V s t := by rw [← p.add]; exact le_add_of_nonneg_right (p.h_nonneg ..)
  have ht : Tendsto (fun n : ℕ => n * d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  exact ge_of_tendsto' ((hV a b).comp ht) (fun n => (iter n).trans (aux ..))

private theorem le (p : IsPotential V g h f) (q : IsPotential V g' h' f')
    (hV : ∀ a b, Tendsto (fun t => V (a + t) (b + t)) atTop (𝓝 0))
    (a b : ℝ) : g a b ≤ g' a b := by
  have hc : Continuous (fun d => g a b - d * f a b) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have := le_of_tendsto
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_mem_nhdsWithin.mono (fun _ hd => sub_nonpos.mp (p.le_eps q hV a b hd)))
  simpa using this

theorem unique (p : IsPotential V g h f) (q : IsPotential V g' h' f')
    (hV : ∀ a b, Tendsto (fun t => V (a + t) (b + t)) atTop (𝓝 0)) :
    g = g' ∧ h = h' := by
  have ge : g = g' := by
    funext a b
    exact (p.le q hV a b).antisymm (q.le p hV a b)
  subst g'
  refine ⟨rfl, ?_⟩
  funext a b
  exact add_left_cancel ((p.add ..).trans (q.add ..).symm)

theorem eq (p : IsPotential V g h f) (q : IsPotential V g' h' f')
    (hV : ∀ a b, Tendsto (fun t => V (a + t) (b + t)) atTop (𝓝 0))
    (hc : ∀ b, Continuous (f' · b)) :
    f = f' := by
  obtain ⟨rfl, rfl⟩ := p.unique q hV
  funext a b
  apply le_antisymm
  · -- bound above by f' to the left
    refine ge_of_tendsto (((hc b).tendsto a).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio a))) ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linear_combination p.hor a b s + q.hor s b a
  · refine le_of_tendsto (((hc b).tendsto a).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi a))) ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linear_combination p.hor a b s + q.hor s b a

end IsPotential
end OAI.NumberTheory.Langlands.LMS
