module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup
public import OAI.NumberTheory.Langlands.CAT0Projection

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.Geometry.Langlands.CAT0Products
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Projecting onto external products

Helper for arithmetic minimization on rows. We use this for pure generic systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C)
variable {A B : Row C}

/-- Properties needed for the geometry of the product subspace. -/
structure ProductMetric : Prop where
  shift {A B : Row C} (x : S A) (y : S B) (t : ℝ) :
    S.mul x (BT.shift y t) = BT.shift (S.mul x y) t
  dist_sq {A B : Row C} (x x' : S A) (y y' : S B) :
    rk x = 0 → rk x' = 0 →
    dist (S.mul x y) (S.mul x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  interp {A B : Row C} (x x' : S A) (y y' : S B) (t : ℝ) :
    S.mul (Langlands.interp x x' t) (Langlands.interp y y' t) =
      Langlands.interp (S.mul x y) (S.mul x' y') t
  dilate {A B : Row C} (x : S A) (y : S B) (t : ℝ) :
    S.mul (Langlands.dilate t x) (Langlands.dilate t y) = Langlands.dilate t (S.mul x y)

def productSet (A B : Row C) : Set (S (A * B)) :=
  {z | ∃ x y, S.mul x y = z}

theorem zero_mem_productSet : (0 : S (A * B)) ∈ S.productSet A B :=
  ⟨_, _, S.mul_zero_zero A B⟩

namespace ProductMetric

open Geometry.Langlands

variable {S} (h : S.ProductMetric)
include h

theorem normalize {z : S (A * B)} (hz : z ∈ S.productSet A B) :
    ∃ x y, rk x = 0 ∧ S.mul x y = z := by
  obtain ⟨x,y,rfl⟩ := hz
  refine ⟨BT.shift x (-rk x), BT.shift y (rk x), ?_, ?_⟩
  · rw [rk_shift, S.mass, one_mul, add_neg_cancel]
  · rw [h.shift, S.shift_mul, shift_shift, neg_add_cancel, shift_zero]

theorem convex : GeoConvex (S.productSet A B) := by
  rintro _ ⟨x,y,rfl⟩ _ ⟨x',y',rfl⟩ t _ _
  exact ⟨_, _, h.interp x x' y y' t⟩

theorem closed : IsClosed (S.productSet A B) := by
  let s := {x : S A | rk x = 0}
  let f : WithLp 2 (s × S B) → S (A * B) := fun z => S.mul z.fst z.snd
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_prodLp]
    exact h.dist_sq _ _ _ _ x.fst.property y.fst.property
  have e : S.productSet A B = Set.range f := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,y,hx,rfl⟩ := h.normalize hz
      exact ⟨WithLp.toLp _ (⟨x,hx⟩, y), rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_, _, rfl⟩
  have hs : IsClosed s := isClosed_eq BTMetric.continuous_rk continuous_const
  have := hs.completeSpace_coe
  rw [e]
  exact hf.isClosedEmbedding.isClosed_range

theorem proj (x : S (A * B)) :
    IsGeoProj (S.productSet A B) x (geoProj (S.productSet A B) x) :=
  h.convex.isGeoProj h.closed.isComplete ⟨_, S.zero_mem_productSet⟩ x

theorem pairing_le [S.Cone] {x p y : S (A * B)}
    (hp : IsGeoProj (S.productSet A B) x p) (hy : y ∈ S.productSet A B) :
    pairing x y ≤ pairing p y := by
  have H (z : S (A * B)) (hz : z ∈ S.productSet A B) :
      pairing x z ≤ pairing x p - dist p 0 ^ 2 + pairing p z := by
    unfold pairing
    linear_combination hp.obtuse z hz / 2
  have h2 := H (Langlands.dilate 2 p) (by
    obtain ⟨u,v,e⟩ := hp.mem
    rw [← e]
    exact ⟨_, _, h.dilate u v 2⟩)
  rw [pairing_dilate_right _ _ zero_le_two, pairing_dilate_right _ _ zero_le_two,
    pairing_self] at h2
  linear_combination H y hy + h2

end ProductMetric
end OAI.NumberTheory.Langlands.LMS
