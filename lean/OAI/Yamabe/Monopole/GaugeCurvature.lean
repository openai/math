module

public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.SpinFormsDef

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-!
## Self-dual curvature contraction

Algebraic curvature term of the positive chiral Dirac square. The curvature
components are normalized as in `DualityComponents.plus` (sum, not average), pairing with
the quadratic moments without extra factors.
-/

open Manifolds
open scoped RealInnerProductSpace

namespace Spinor

local notation "e" => Rn.basis 4

private theorem six {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Fin 4 → Fin 4 → V) (diag : ∀ i, f i i = 0)
    (sym : ∀ i j, f i j = f j i) :
    (1/2:ℝ) • ∑ i, ∑ j, f i j =
      (f 0 1 + f 2 3) + (f 0 2 + f 1 3) + (f 0 3 + f 1 2) := by
  have h : ∑ i, ∑ j, f i j =
      (2:ℝ) • ((f 0 1 + f 2 3) + (f 0 2 + f 1 3) + (f 0 3 + f 1 2)) := by
    simp only [Fin.sum_univ_four, diag]
    rw [sym 1 0, sym 2 0, sym 2 1, sym 3 0, sym 3 1, sym 3 2, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem contract_cliff (F : Alternating E4 Spinor 2) :
    (1/2:ℝ) • ∑ i, ∑ j, cliff' (e i) (cliff (e j) (F ![e i, e j])) =
      ∑ i : Fin 3, -(cliff (e i.succ) (DualityComponents.plus F i)) := by
  have h23 (x) : cliff' (e 2) (cliff (e 3) x) = -(cliff (e 1) x) := by
    rw [cliff'_apply, cliff_apply, ← scalar_mul, cliff_apply]
    have q : star (E4.quat (e 2)) * E4.quat (e 3) = E4.quat (e 1) := by ext <;> simp
    rw [q]
  have h13 (x) : cliff' (e 1) (cliff (e 3) x) = cliff (e 2) x := by
    rw [cliff'_apply, cliff_apply, ← scalar_mul, cliff_apply]
    have q : star (E4.quat (e 1)) * E4.quat (e 3) = -E4.quat (e 2) := by ext <;> simp
    rw [q, map_neg, _root_.neg_apply, neg_neg]
  have h12 (x) : cliff' (e 1) (cliff (e 2) x) = -(cliff (e 3) x) := by
    rw [cliff'_apply, cliff_apply, ← scalar_mul, cliff_apply]
    have q : star (E4.quat (e 1)) * E4.quat (e 2) = E4.quat (e 3) := by ext <;> simp
    rw [q]
  rw [six]
  · rw [h23, h13, h12, cliff'_zero, cliff'_zero, cliff'_zero]
    simp [DualityComponents.plus_apply, Fin.sum_univ_three, sub_eq_add_neg, neg_add, -neg_add_rev]
  · intro i
    have : F ![e i,e i] = 0 := F.map_eq_zero_of_eq' _ 0 1 rfl (by decide)
    rw [this, map_zero, map_zero]
  · intro i j
    by_cases h : i = j
    · rw [h]
    rw [DualityComponents.alt_flip F (e j) (e i), map_neg, map_neg]
    apply eq_neg_iff_add_eq_zero.mpr
    rw [cliff'_cliff_add, (Rn.basis 4).orthonormal.2 h, mul_zero, zero_smul]

theorem inner_cliff_curvature (F : Alternating E4 GaugeAlgebra 2) (v : Spinor) :
    ⟪(1/2:ℝ) • ∑ i, ∑ j, cliff' (e i) (cliff (e j) (act (F ![e i, e j]) v)), v⟫ =
      ⟪DualityComponents.plus F, moment v⟫ := by
  change ⟪(1/2:ℝ) • ∑ i, ∑ j, cliff' (e i)
    (cliff (e j) ((Alternating.map (act.flip v) F) ![e i, e j])), v⟫ = _
  rw [contract_cliff, DualityComponents.plus_map, sum_inner, DualityComponents.inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DualityComponents.mapL_apply, real_inner_comm (moment v i), inner_moment]
  rfl

end Spinor

end Yamabe.Monopole

end

end

end OAI
