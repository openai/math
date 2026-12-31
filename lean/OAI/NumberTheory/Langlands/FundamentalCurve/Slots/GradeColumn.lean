module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Column
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ShortExactA.Three
import Mathlib.Tactic.Linarith

/-!
# Slot and grade columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace Slots

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  {u v w : ℝ} {a b c a' b' a'' b'' : Profile G}

variable (S : Slots R G)

@[instance_reducible] def column (a : Profile G) : Column R.C where
  obj w := (S.slot w a).obj
  rad p u w := S.rad p u w a

@[instance_reducible] def gradeColumn (a b : Profile G) : Column R.C where
  obj w := (S.grade w a b).obj
  rad p u w := S.grad p u w a b

variable {S}
variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {p q : Nat.Primes}

namespace Valid

variable (V : S.Valid)
include V

theorem regular (a : Profile G) :
    (S.column a).Regular S.uses {w | S.OK w a} where
  self := V.rad_self
  trans := V.rad_trans
  comm := V.rad_comm
  monic := V.rad_monic
  square hp hq d hu l m e := (V.square hp hq d hu l m e).exact

theorem grade_square {v' : ℝ} (hp : p ∈ S.uses) (hq : q ∈ S.uses) (d : p ≠ q)
    (h : S.GOK u a b) (l : u ≤ v) (m : u ≤ v') (e : v - u = w - v') :
    ShortExactA (bip.lift (S.grad p u v a b) (S.grad q u v' a b))
      (bip.desc (S.grad q v w a b) (- S.grad p v' w a b)) := by
  have k : v ≤ w := by linarith
  have k' : v' ≤ w := by linarith
  have hv := V.gmono h l
  have hv' := V.gmono h m
  refine (V.inc_short h).three_by_three_top ((V.inc_short hv).bip (V.inc_short hv'))
    (V.inc_short (V.gmono h (l.trans k))) (V.square hp hq d h.right l m e)
    (V.square hp hq d h.left l m e) ?_ ?_ ?_ ?_
  · apply bip.ext_in <;> simp [V.grad_inc hp h l, V.grad_inc hq h m]
  · apply bip.ext_out <;> simp [V.grad_inc hq hv k, V.grad_inc hp hv' k']
  · apply bip.ext_in <;> simp [V.rad_res hp h l, V.rad_res hq h m]
  · apply bip.ext_out <;> simp [V.rad_res hq hv k, V.rad_res hp hv' k']

theorem grade_regular (a b : Profile G) :
    (S.gradeColumn a b).Regular S.uses {w | S.GOK w a b} where
  self := V.grad_self
  trans := V.grad_trans
  comm := V.grad_comm
  monic := V.grad_monic
  square hp hq d hu l m e := (V.grade_square hp hq d hu l m e).exact

end Valid
end Slots
end OAI.NumberTheory.Langlands.FundamentalCurve
