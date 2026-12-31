module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dye
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.LMS.Replication
import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # Gaussian dye induced by a print -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]

namespace LMS

open Geometry.Langlands

variable (S : LMS C) {A B : Row C}

theorem displacement_gate (e : A.Iso B) (x y : S A) :
    displacement (S.act e x) (S.act e y) = displacement x y := by
  refine displacement_eq _ _ (integrable_displacement ..) (fun s => ?_)
  rw [callPayoff_displacement, ← S.act_shift, S.gap_act]

theorem displacement_gate_zero (e : A.Iso B) (x : S A) :
    displacement 0 (S.act e x) = displacement 0 x :=
  (S.act_zero e) ▸ S.displacement_gate e 0 x

end LMS
namespace EN.Print
open ArithmeticIntersections.Selection
variable {S : LMS C} {K : LabelKit} {G : Geo K} {t}
    {F : SGFun K.groupoid (Row.core C)} (P : Print G S F t)

theorem isSquare {l : Ladder K} {x} (hx : l.Square x) :
    S.IsSquare (fun n => (F.mulIso _ _).trans (F.iso (l.join n))) (fun n => P (x n)) := by
  intro n
  dsimp only
  rw [← hx n, P.map_push, P.map_tens, S.act_trans]

theorem rk_image {A} (x : State G A) : rk (P x) = 0 :=
  (P.centered x).rk_eq

def dye (hc : S.Convolution)
    (ha : ∀ A t, IsGaussian (displacement 0 (P (anchor G A t)))) : Dye G where
  clean x := IsGaussian (displacement 0 (P x))
  closed A := isClosed_isGaussian_displacement.preimage
    ((continuous_const (y := 0)).prodMk (P.continuous A))
  clean_anchor := ha
  clean_push _ _ := by rw [P.map_push, S.displacement_gate_zero]
  clean_tens {A B} _ _ hx hy := by
    rw [P.map_tens, S.displacement_gate_zero, ← S.mul_zero_zero (F.row A) (F.row B), hc]
    infer_instance
  clean_factor l m x y hx hy h := by
    rw [P.map_tens, S.displacement_gate_zero] at h
    constructor
    · exact ((P.isSquare hx).replicated_of_mul_left hc (fun _ => P.rk_image _)
        _ (P.rk_image _) h).gaussian 0
    · exact ((P.isSquare hy).replicated_of_mul_right hc (fun _ => P.rk_image _)
        _ (P.rk_image _) h).gaussian 0
  clean_interp l x y t hx hy hgx hgy := by
    have h := (P.isSquare hx).replicated hc (fun _ => P.rk_image _) hgx
    have k := (P.isSquare hy).replicated hc (fun _ => P.rk_image _) hgy
    rw [P.map_interp]
    exact (h.interp k hc t).gaussian 0

end EN.Print
end OAI.NumberTheory.Langlands
