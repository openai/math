module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
public import Mathlib.Analysis.InnerProductSpace.Continuous


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped RealInnerProductSpace unitInterval

universe u v

variable {R : Type u} [GateSystem R] (X : R → Type v)
  [Wires X] [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [Anchor X]

structure Centroid where
  H : Type (max u v)
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  cen {A} : X A → H
  lip {A : R} : LipschitzWith 1 (@cen A)
  affine {A} (x y : X A) (t : I) :
    cen (chord x y t) = (1 - (t : ℝ)) • cen x + (t : ℝ) • cen y
  pair {A B} (x y : X A) (z w : X B) :
    pairing x y z w = ⟪cen y - cen x, cen w - cen z⟫
  cen_base (A) : cen (basePt A) = 0
  cen_pack {A B} (x : X A) (y : X B) : cen (x ⊠ y) = cen x + cen y
  cen_run {A B} (g : A ⇝ B) (x : X A) : cen (run g x) = cen x
  dense : Dense {v | ∃ (A : R) (x y : X A), cen y - cen x = v}

attribute [instance] Centroid.normed Centroid.innerSpace Centroid.complete
attribute [simp] Centroid.cen_base Centroid.cen_pack Centroid.cen_run

namespace Centroid
variable {X} (d : Centroid X) {A B : R}

theorem test {u v : d.H} (h : ∀ A (x : X A), ⟪u, d.cen x⟫ = ⟪v, d.cen x⟫) :
    u = v := by
  apply ext_inner_right ℝ
  intro a
  refine (closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id))) (d.dense a)
  rintro _ ⟨_,x,y,rfl⟩
  change ⟪u, d.cen y - d.cen x⟫ = ⟪v, d.cen y - d.cen x⟫
  rw [inner_sub_right, inner_sub_right, h _ y, h _ x]

theorem balanced (x y : X A) : Balanced x y ↔ d.cen x = d.cen y := by
  rw [balanced_iff, d.pair, inner_self_eq_zero, sub_eq_zero, eq_comm]

theorem dist_sq_pack (x y : X A) (z w : X B) :
    dist (x ⊠ z) (y ⊠ w)^2 =
      dist x y ^ 2 + dist z w ^ 2 + 2 * ⟪d.cen y - d.cen x, d.cen w - d.cen z⟫ := by
  rw [sq_pack_eq, d.pair]

theorem dist_sq_double (x y : X A) :
    dist (x ⊠ x) (y ⊠ y)^2 =
      2 * dist x y ^ 2 + 2 * dist (d.cen x) (d.cen y) ^ 2 := by
  rw [d.dist_sq_pack, real_inner_self_eq_norm_sq, dist_comm (d.cen x), dist_eq_norm,
    two_mul (dist x y ^ 2)]

@[fun_prop]
theorem continuous : Continuous (d.cen (A := A)) := d.lip.continuous

end Centroid
end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
