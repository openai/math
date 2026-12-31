module

public import OAI.NumberTheory.Langlands.Charts.SeamDefs
public import OAI.NumberTheory.Langlands.LMS.Defs
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Recovery of metric systems from priced seams

Output interface of P1 realization:Q:recover, in paired form. (One gets the
upper system on opposite rows by taking the opposite of the recovered LMS,
and can restrict to the generated closed subsystem.)
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.Charts.Price
open MeasureTheory Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}

structure Recovery (P : H.Price) where
  S : LMS C
  map {A} : H A → S A
  map_origin (A) : map (H.origin A) = 0
  map_shift {A} (x : H A) (t : ℝ) : map (H.shift x t) = BT.shift (map x) t
  map_act {A B} (e : A.Iso B) (x : H A) :
    map (H.act e x) = S.act e (map x)
  map_sum {A B} (h : A.Same B) (x : H A) (y : H B) :
    map (H.sum h x y) = S.sum h (map x) (map y)
  map_mul {A B} (x : H A) (y : H B) :
    map (H.mul x y) = S.mul (map x) (map y)
  convolution {A B} (x x' : S A) (y y' : S B) :
    displacement (S.mul x y) (S.mul x' y') = displacement x x' ∗ displacement y y'
  exp_bound {A} (x y : H A) {J : ℝ} (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t / J)) (displacement (map y) (map x)) ∧
    ∫ t, Real.exp (t / J) ∂(displacement (map y) (map x)) ≤ P.Q x y J
  expansion {A} (x y : H A) :
    Tendsto (fun J => J ^ 2 * (P.Q x y J - 1 - (rk (map x) - rk (map y)) / J)) atTop
      (𝓝 (dist (map x) (map y) ^ 2 / 2))
  lower {A} (x y : H A) {J : ℝ} (hJ : 0 < J) :
    Real.exp ((rk (map x) - rk (map y)) / J) ≤ P.Q x y J
  upper {A} (x y : H A) {J : ℝ} (hJ : 2 ≤ J) :
    J ^ 2 * (P.Q x y J - 1 - (rk (map x) - rk (map y)) / J)
      ≤ 100 * (1 + P.Q x y 1 + P.Q y x 1)
  order {A} (x y : H A) (h : ∀ J : ℝ, 0 < J → P.Q x y J ≤ 1) : map x ≤ map y

end OAI.NumberTheory.Langlands.Charts.Price

namespace OAI.NumberTheory.Langlands

/-- P1 realization:Q:recover (paired). -/
class RecoveryAPI : Prop where
  recovery {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} (P : H.Price) :
    P.Good → Nonempty P.Recovery

end OAI.NumberTheory.Langlands

