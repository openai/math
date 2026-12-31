module

public import OAI.NumberTheory.Langlands.OC.Prism.PrismCarry
public import OAI.NumberTheory.Langlands.Ribbon.RailFits
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.TwistBaseChangeLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Prism for degree rescaling
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Prism

open Arith

variable (c : {x : ℝ // 0 < x}) {R : Arith}

def charge (n : ℕ) : ℝ := -(n * Real.log c.val)

theorem charge_add (n m : ℕ) : charge c n + charge c m = charge c (n+m) := by
  simp [charge, add_mul, add_comm]

theorem charge_zero : 0 = charge c 0 := by simp [charge]

theorem fits_scale {A B : R.Bundle} {e} (h : A.Fits B e) :
    (A.scale c).Fits (B.scale c) e :=
  ⟨h.hom, h.inv⟩

theorem budget_scale {A B : R.Bundle} {f D} (h : A.Budget B f D) :
    (A.scale c).Budget (B.scale c) f ((R.scaleMap c).twist D) := by
  erw [Bundle.budget_form_iff]
  have hm := (R.scaleMap c).budget h
  rw [Bundle.budget_form_iff, ← AddMap.form_bundle, ← AddMap.form_bundle,
    scaleMap_form, scaleMap_form] at hm
  exact hm

theorem charge_rank {I : Ribbon R.B} (hI : I.Valid) (n : ℕ) (A : R.Bundle) :
    ((I.holdBundle A (charge c n)).scale c).rank = A.rank * c.val ^ n := by
  calc
    _ = A.rank * (I.bun (charge c n)).rank := R.rank_tensor _ _
    _ = _ := by rw [hI.rank, charge, neg_neg, Real.exp_nat_mul, Real.exp_log c.property]

def rescale {I : Ribbon R.B} (hI : I.Valid) : Prism R (R.scale c) c.val where
  send n A := (I.holdBundle A (charge c n)).scale c
  map n m _ _ f := I.genericRibbon.holdMap f (charge c n) (charge c m)
  neutral _ _ h := (Bundle.scale_neutral ..).mpr (hI.neutral_hold h _)
  rank := charge_rank c hI
  id n A := I.genericRibbon.holdMap_id A.gen (charge c n)
  add n m _ _ f g := I.genericRibbon.holdMap_add f g (charge c n) (charge c m)
  seq {_ _ k} h _ _ _ _ f g :=
    I.genericRibbon.holdMap_seq (z := charge c k) (.inl (congrArg (charge c) h)) f g
  unit := I.genericRibbon.holdUnit _ (charge_zero c)
  mul n m A B := I.genericRibbon.holdMul A.gen _ B.gen _ _ (charge_add c n m)
  fits_unit := fits_scale c (I.fits_holdUnit (charge_zero c))
  fits_mul n m A B := fits_scale c (I.fits_holdMul A B (charge_add c n m))
  tensor {n m k l} h _ _ _ _ _ f g :=
    I.genericRibbon.holdMul_nat f g (charge_add c n m) (charge_add c k l)
      (.inl (congrArg (charge c) h))
  assoc n m k A B C := I.genericRibbon.hold_assoc A.gen B.gen C.gen
    (charge_add c n m) (charge_add c m k) (charge_add ..) (charge_add ..)
  braid n m A B := I.genericRibbon.hold_braid A.gen B.gen (charge_add c n m) (charge_add ..)
  lUnit n A := I.genericRibbon.hold_lunit A.gen (charge_zero c) (charge_add c 0 n)
  rUnit n A := I.genericRibbon.hold_runit A.gen (charge_zero c) (charge_add c n 0)
  twist := (R.scaleMap c).twist
  twist_add := (R.scaleMap c).twist_add
  mono := (R.scaleMap c).twist_mono
  degree := (R.scaleMap c).deg_twist (fun _ => rfl)
  lub := (R.scaleMap c).lub_twist
  budget {n m} _ _ _ _ _ h :=
    budget_scale c (I.budget_hold h (charge c n) (charge c m))

theorem rescale_matches {B : Base} {I : Ribbon B.R.B} (hI : I.Valid) :
    Matches (A := B) (B := B.scale c) (rescale c hI) where
  path F v a := by
    have h : c.val * (a / c.val) = a := mul_div_cancel₀ _ c.property.ne'
    exact Twist.ext (((B.place F v).scales_scale c).reshape.path h)
  scalar x := by
    let f := B.R.unit.map B.R.unit (B.scalar x)
    change (I.genericRibbon.holdUnit _ (charge_zero c)).hom ≫ₐ
      I.genericRibbon.holdMap f (charge c 0) (charge c 0) ≫ₐ
      (I.genericRibbon.holdUnit _ (charge_zero c)).inv = f
    rw [← Mor.seq_assoc, I.genericRibbon.hold_scalar, Mor.seq_assoc]
    simp
