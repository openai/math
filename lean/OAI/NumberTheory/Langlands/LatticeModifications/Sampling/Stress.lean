module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cone
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Stress

Conclusion of Paper 4, Lemma 13.1.2, real version. `Stress C q F` means `F` obeys
the stress estimate on the `C`-hierarchy, with slope budget `q` (`1/e` in the lemma).
See also StressRaw for a derivation from barrier hypotheses.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

variable {r : ℕ}

/-- Stress on the unified depth domain (including vectors with trailing zeros).
The one-sided Lipschitz property subsumes monotonicity, continuity (giving all
successive boundary limits), and the simplex bound. -/
structure Stress (C : Cone r) (q : ℝ) (F : (Fin r → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ q
  concave : ConcaveOn ℝ C.dom F
  bound {x y} : x ∈ C.dom → y ∈ C.dom → ∀ d : ℝ, 0 ≤ d →
    (∀ i, y i ≤ x i + d) → F y ≤ F x + q * d

namespace Stress

variable {C : Cone r} {q : ℝ} {F : (Fin r → ℝ) → ℝ} (h : Stress C q F)
include h

lemma mono : MonotoneOn F C.dom := by
  intro x hx y hy hxy
  simpa using h.bound hy hx 0 le_rfl (fun i => by simpa using hxy i)

lemma lipschitz : LipschitzOnWith q.toNNReal F C.dom := by
  have aux {x y} (hx : x ∈ C.dom) (hy : y ∈ C.dom) :
      F x ≤ F y + q * dist x y := by
    apply h.bound hy hx _ dist_nonneg
    intro i
    have := dist_le_pi_dist x y i
    rw [Real.dist_eq, abs_le] at this
    linarith
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.dist_eq, abs_le]
  have hyx := aux hy hx
  rw [dist_comm] at hyx
  rw [Real.coe_toNNReal _ h.nonneg]
  constructor <;> linarith [aux hx hy]

lemma boundary {m t} (ht : C.Level m t) (hm : m < r) (a : ℝ) :
    Tendsto (fun s => F (Cone.step m t a s)) (𝓝[>] 0) (𝓝 (F t)) :=
  (h.lipschitz.continuousOn t ht.mem).tendsto.comp <|
    tendsto_nhdsWithin_iff.mpr ⟨Cone.tendsto_step .., (ht.step hm a).mono fun _ h => h.mem⟩

lemma simplex {x : Fin r → ℝ} (hx : C.Level r x) (g : Fin r → ℝ)
    (hg : ∀ y, C.Level r y → F y ≤ F x + ∑ i, g i * (y i - x i)) :
    (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ q := by
  constructor
  · intro i
    let y (s : ℝ) (j : Fin r) := x j + if i = j then s else 0
    have ty : Tendsto y (𝓝[>] 0) (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases hij : i = j
      · simpa [y, hij] using ((tendsto_const_nhds (x := x j)).add
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
      · simp [y, hij]
    obtain ⟨s, hs, hpos⟩ := ((ty.eventually hx.eventually_full).and self_mem_nhdsWithin).exists
    change 0 < s at hpos
    have hxy : x ≤ y s := fun j => by simp [y, apply_ite, hpos.le]
    have := (h.mono hx.mem hs.mem hxy).trans (hg _ hs)
    simp [y, mul_ite] at this
    exact nonneg_of_mul_nonneg_left this hpos
  · let y (s : ℝ) (j : Fin r) := x j - s
    have hy0 : y 0 = x := by ext; simp [y]
    have ty : Tendsto y (𝓝[>] 0) (𝓝 x) := by
      rw [← hy0]
      exact (show Continuous y from continuous_pi fun _ =>
        continuous_const.sub continuous_id).continuousWithinAt
    obtain ⟨s, hs, hpos⟩ := ((ty.eventually hx.eventually_full).and self_mem_nhdsWithin).exists
    change 0 < s at hpos
    have hu := h.bound hs.mem hx.mem s hpos.le (by simp [y])
    have hv := hg _ hs
    have : ∀ i, y s i - x i = -s := by intro i; dsimp [y]; ring
    simp_rw [this, ← Finset.sum_mul] at hv
    exact le_of_mul_le_mul_right (by linarith) hpos

end Stress
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
