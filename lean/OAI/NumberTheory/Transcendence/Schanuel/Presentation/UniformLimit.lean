module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformEstimate
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

/-!
# Hub uniformity also on wet generators
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

theorem Uniform.of_estimates : Uniform := by
  intro m X _ _ t K ht
  filter_upwards [Gen.uniform_glide X m (t*K) ht, eventually_gt_atTop 0,
    (tends_breeze m).eventually (gt_mem_nhds ht)] with h hu hp hc b et g em s hs a d hg
  subst m
  subst t
  have dry := sheetTransport_small (g.dry s) (hg.shade.stave s)
    (fresh_iff.mpr s.right_mul) b hp (le_of_lt hc)
  rw [Gen.total] at dry ⊢
  change _ ≤ _ + 9 * d * (a + g.portLayout.rad + b.t) at dry
  have wet := mul_le_mul_of_nonneg_left (abs_le.mp (hu b g rfl s (by
    intro i
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hs i) ht.le))).2 (Nat.cast_nonneg (Fintype.card X))
  rw [g.vol_dry s]
  linarith only [dry,wet, mul_le_mul_of_nonneg_right hg.card ht.le,
    mul_nonneg hg.size_nonneg ht.le,
    mul_nonneg hg.size_nonneg (add_nonneg hg.err_nonneg g.portLayout.rad_nonneg)]
