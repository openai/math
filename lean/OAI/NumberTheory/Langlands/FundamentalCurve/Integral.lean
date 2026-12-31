module

public import OAI.NumberTheory.Langlands.ExactWaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeAPI
import OAI.NumberTheory.Langlands.ModeIrred

/-!
# Integrality from volume

Pre-height part of P2 §44. Here we state the needed input (`VolumeInput`)
from the construction of matrix volumes from exact waves. The integrality
of predicted multiplicities follows by integral trace and a low-rank
projection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory MatrixVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (M : UDual G → Measure ℝ)

/-- Exact waves yield a volume. -/
def VolumeInput : Prop :=
  ∀ p : TimeMode G, 0 < p.cost M →
  ∀ W, ExactWaves p W → ExactEnergy M p W →
    ∃ V, Laws p.alg (p.cost M) V

variable {M} [IntegralityTheorem]

theorem Waves.integralTrace (h : Waves M) (v : VolumeInput M) (p : TimeMode G) :
    IntegralTrace p.alg (p.cost M) := by
  rcases (p.cost_nonneg M).eq_or_lt with hc | hc
  · intro _ _ _ _
    exact ⟨0, by rw [← hc, zero_mul, Nat.cast_zero]⟩
  obtain ⟨W, hw, he⟩ := h.waves p hc
  obtain ⟨_, hV⟩ := v p hc W hw he
  exact IntegralityTheorem.result hV

theorem Waves.cost_nat (h : Waves M) (v : VolumeInput M) (p : TimeMode G) :
    ∃ n : ℕ, p.cost M = n := by
  have hd : (p.dim : ℝ) ≠ 0 := by exact_mod_cast p.dim_pos.ne'
  simpa [theta, hd] using h.integralTrace v p 1 (one_mem _) (star_one _) (mul_one _)

theorem Waves.predicted_nat (h : Waves M) (v : VolumeInput M) (p : TimeMode G) :
    ∃ n : ℕ, p.predicted M = n := by
  obtain ⟨X, hx, sx, xx, tx⟩ := h.projection p
  obtain ⟨k, hk⟩ := h.integralTrace v p X hx sx xx
  rw [TimeMode.cost, theta] at hk
  have hd : (p.dim : ℝ) ≠ 0 := by exact_mod_cast p.dim_pos.ne'
  have e : p.orbitCard * p.predicted M * X.trace.re = 2 * k := by
    rw [← hk]
    field_simp
  rcases tx with tx | ⟨hc, tx⟩
  · rw [tx, Complex.one_re, mul_one, TimeMode.orbitCard] at e
    split at e
    · exact ⟨2 * k, by simpa using e⟩
    · exact ⟨k, by simpa using e⟩
  · rw [tx, TimeMode.orbitCard, ite_eq_left hc, mul_comm _ (2 : ℂ).re] at e
    exact ⟨k, by simpa using e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
