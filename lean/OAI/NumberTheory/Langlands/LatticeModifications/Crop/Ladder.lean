module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Singer
import OAI.NumberTheory.Langlands.VelocityChip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Basic
import all OAI.CategoryTheory.Langlands.ReductionContact

/-!
# Coupon ladder of a beam

Reuse the two clipping steps of ReductionContact (import-all for its
private lemmas `clip_lower`, `clip_upper`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands Langlands

open Langlands.EN Langlands.Lab Langlands.Rack Langlands.FB
open scoped Langlands.Ac

section
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

variable [VelocityKit.{0}] {A : Row (FB C)}
open Langlands.EBT Langlands.LForm Langlands.CForm

private lemma chip_coin (s : Cut A) {d} (hd : 0 ≤ d) :
    (A.asCell (shift (coin A d s) d)).val =
      chip (0 : (base A.obj).Cell).val s d := by
  rw [coin,slot,← Row.point_shift,A.asCell_point,
    BL.shift_eq_move, ← ray_ind_base _ hd,ray_ind_val _ _ _ hd]

omit [GenericKit] [LengthComplete C] [VelocityKit] in
private lemma pay_d (x : system C A) {d} (hd : 0 ≤ d) :
    shift (pay 0 d x) d = (shift x d ⊔ 0) ⊓ shift 0 d := by
  rw [pay,shift_sup,shift_inf,BT.shift_shift,neg_add_cancel,BT.shift_zero,
    sup_comm (shift x d),sup_inf_assoc_of_le _ (le_shift _ hd),sup_comm]

private lemma step {x : system C A} (F : Score2 (Cut A)) (s : ℝ)
    {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t)
    (hx : A.asCell x = ((base A.obj).velocity F).ray 0 t) :
    coin A d (F.ge s) ≤ pay 0 d (shift x (-(s*t))) ∧
    pay 0 d (shift x (-(s*t+d))) ≤ coin A d (F.ge s) := by
  constructor <;>
    rw [← shift_le_shift_iff (t := d),pay_d _ hd,BT.shift_shift,← A.asCell_le,
      A.asCell_inf,A.asCell_sup,← EBT.Cell.val_le,chip_coin _ hd,A.asCell_shift,
      A.asCell_shift,A.asCell_zero,hx,EBT.Cell.val_inf,EBT.Cell.val_sup,
      EBT.Cell.val_shift,EBT.Cell.val_shift,velocity_ray_val,← advance_addConst]
  · rw [show -(s*t)+d = d-t*s by ring]
    simpa [Score.ge_scale _ ht, mul_comm t, ht.ne'] using
      clip_lower (0 : (base A.obj).Cell).val ((F.scale t).addConst (d-t*s)) hd
  · rw [show -(s*t+d)+d = -(t*s) by ring]
    simpa [Score.ge_scale _ ht, mul_comm t, ht.ne'] using
      clip_upper (0 : (base A.obj).Cell).val ((F.scale t).addConst (-(t*s))) hd

namespace Singer

variable (q : Singer R p C) {L : Lab K} {m : Micro} {b : RayBeam (State q.geo L)}

omit [LMS.CompletionTheory] in
lemma price_tag (hb : b.variance = m.peak^2) (s) :
    sale (q.row L) ((q.vocal.score b.dir).ge (strike m s)) = m.leafTail s := by
  rw [sale,q.dim,div_one]
  have h := q.valid.vocal.law b.dir
  rw [b.speed,hb] at h
  exact (Score.law_real_Ici _ _).symm.trans
    (congrArg (fun μ : MeasureTheory.Measure ℝ => μ.real (Set.Ici (strike m s))) h)

lemma ladder (hb : b.variance = m.peak^2) {H d} (hh : 0 < H) (hd : 0 ≤ d) :
    Ladder m H d 0 (q.sing (b.point (late m H)))
      (fun s => coin (q.row L) d ((q.vocal.score b.dir).ge (strike m s))) := by
  have ht : 0 < late m H := by unfold late; positivity
  have a := q.valid.vocal.ray b.dir 0 (late m H)
  rw [b.dir_ray ht.le,q.valid.vocal.cold] at a
  have k (s : ℝ) := step (A := q.row L) (q.vocal.score b.dir) (strike m s) hd ht
    ((q.as_sing _).trans a.symm)
  exact {
    anti := fun _ _ h => coin_mono _ ((q.vocal.score b.dir).ge_antitone
      (by unfold strike; gcongr))
    coupon := fun s => by rw [← q.price_tag hb]; exact coupon _ hd _
    lower := fun s => (k s).1
    upper := fun s => (k s).2
  }

end Singer

end

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

private lemma pay_more (x o : S A) (b : S B) (d) :
    pay (S.mul o b) d (S.mul x b) = S.mul (pay o d x) b := by
  simp only [pay,S.mul_sup_left,S.mul_inf_left,S.shift_mul]

lemma Ladder.pad {m H d} {o z : S A} {E : ℝ → S A}
    (h : Ladder m H d o z E) (b : S B) :
    Ladder m H d (S.mul o b) (S.mul z b) (fun s => S.mul (E s) b) where
  anti _ _ ht := S.mul_mono (h.anti ht) le_rfl
  coupon s := (h.coupon s).pad b
  lower s := by rw [← S.shift_mul,pay_more]; exact S.mul_mono (h.lower s) le_rfl
  upper s := by rw [← S.shift_mul,pay_more]; exact S.mul_mono (h.upper s) le_rfl

lemma Panel.pad {X : Type} [MetricSpace X] {f : X → S A}
    (h : Panel f) (b : S B) : Panel (fun x => S.mul (f x) b) where
  cost x y u := by rw [← S.shift_mul,S.gap_mul_left,h.cost]
  geo x y t ht := by
    rw [h.geo _ _ ht]
    exact (S.isometry_mul_left A b).interp _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
