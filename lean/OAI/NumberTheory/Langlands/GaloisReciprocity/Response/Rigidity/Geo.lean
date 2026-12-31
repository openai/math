module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Shadow
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Compress

/-!
# Geometric inputs from tangent calculus
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

private lemma sum_bound {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    (x y z w : Y) (D : ℝ)
    (h : pairing x x + pairing y y + pairing z z -
      2 * pairing y x - 2 * pairing z x + 2 * pairing y z ≤ D) :
    pairing y w + pairing z w ≤ pairing x w + √D * dist w 0 := by
  have hd : dist (coneAdd y z) x ≤ √D := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self]
    linarith [pairing_coneAdd_ge y z x]
  apply (pairing_coneAdd_ge y z w).trans
  have h := (abs_le.mp (abs_pairing_sub_le (coneAdd y z) x w)).2.trans
    (mul_le_mul_of_nonneg_right hd dist_nonneg)
  linarith

open Tits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] [CAT0 X]

private lemma facts {p : X} (b : Bath ι p) : TangFacts b where
  coco x u v := by linarith [busemann_add x p u v]
  lower x y := pairing_le_tpair x y p
  symm x y := tpair_comm x y p
  zero x := by rw [tpair_eq, zero_tangent, pairing_zero]
  sum_bound x y z w D h := by
    simp only [tpair_eq] at h ⊢
    rw [← tangent_speed w p]
    apply sum_bound
    simpa only [pairing_self, tangent_speed] using h
  plus := b.tpair_velPos
  speed H := (tangent_speed _ p).symm.trans (b.dist_velPos_zero H)
  add := b.probeV_add
  smul x H _ hr := b.probeV_smul x hr H

theorem peelGeo : PeelGeo where
  geo b := facts b

def tangentScene (p : X) : Scene p where
  Y := CATangent p
  tan x := x.tangent p
  pair x y := (tpair_eq x y p).symm
  sq x := by rw [pairing_self, tangent_speed]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
