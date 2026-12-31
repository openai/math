module

import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeFuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoothOffice
import OAI.NumberTheory.Langlands.FuelChain

/-!
# Centered and uncentered fuel of a sleeve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open scoped ENNReal

namespace Sleeve
variable {X : C} (l : Sleeve S X)

def priceV (i : Fin l.n) (Z : M.Sq l.s.slot) : Office (l.F.Cell i) :=
  (shelf l.s (l.F.le i) Z).shift (M.eval (l.slope i) Z)

def fare (Z : M.Sq l.s.slot) (a : ℝ) : ℝ≥0∞ :=
  l.F.chainFuel l.s.reg (fun u => l.d Z u + a * rk u)

structure Lined : Prop where
  sheet : l.s.Valid
  regular : ∀ k, l.s.reg (l.F.cut k)

structure Thick : Prop extends l.Lined where
  finite : ∃ Z, M.PD Z ∧ l.width Z ≠ ∞

lemma Valid.thick {l : Sleeve S X} (h : l.Valid) : l.Thick :=
  ⟨⟨h.sheet,h.regular⟩,h.finite⟩

lemma Thick.valid {l : Sleeve S X} (h : l.Thick) (pos : 0 < len C X) : l.Valid :=
  ⟨h.sheet,pos,h.regular,h.finite⟩

omit [LengthComplete C] in
lemma tension_eq (Z) : l.tension Z = ∑ i, (l.priceV i Z).fuel' := rfl

omit [LengthComplete C] in
lemma topV (i Z) : (l.priceV i Z).d ⊤ = 0 := by
  change l.d Z (l.F.hi i) - l.d Z _ - _ * l.F.mass i = _
  rw [← l.eval_pay, mul_comm, sub_self]

lemma fare_zero (Z) : l.fare Z 0 = l.width Z := by simp [fare,width]

namespace Lined
variable {l : Sleeve S X} (h : l.Lined)
include h

section
omit [LengthComplete C] [Measured C]
lemma lo (i) : l.s.reg (l.F.lo i) := h.regular _
lemma hi (i) : l.s.reg (l.F.hi i) := h.regular _
lemma board : Board l.s :=
  ⟨h.sheet.monic, by simpa using h.regular (Fin.last _)⟩
end

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {Z : M.Sq l.s.slot}

omit [LengthComplete C] in
lemma good (hz : M.PSD Z) : GoodRaw l.s.reg (l.d Z) where
  bot := bBot _
  top := h.board.top
  zero := by simp [d,bZero]
  bounded := ⟨0, fun _ hu => Booth.laws.semistable hu hz⟩
  sup := bSup
  inf := h.board.inf
  supermod hx hy := h.board.supMod hx hy hz

lemma goodV (hz : M.PSD Z) (i) : (l.priceV i Z).Good :=
  Office.shiftGood (p := shelf ..) ((h.good hz).cell _ (h.lo i) (h.hi i)) _

lemma fare_shift (hz : M.PSD Z) (a) :
    l.fare Z a = l.tension Z + ∑ i, ENNReal.ofReal
      ((M.eval (l.slope i) Z + a)^2 * l.F.mass i) := by
  rw [fare,FlagChain.chainFuel,tension_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ =>
    Office.fuel_add (p := l.priceV i Z) (h.goodV hz i).toIsRaw (l.topV i Z)
      (M.eval (l.slope i) Z + a) _ ?_
  intro x
  simp only [priceV, Office.shift,shelf,d,RankIcc.rk_eq]
  ring

lemma bounded_iff (hz : M.PSD Z) : l.tension Z ≠ ∞ ↔ l.width Z ≠ ∞ := by
  rw [← fare_zero,h.fare_shift hz]
  simp

lemma fare_ne_top (hz : M.PSD Z) (hf : l.tension Z ≠ ∞) (a) : l.fare Z a ≠ ∞ := by
  rw [h.fare_shift hz]; simp [hf]

lemma fare_real (hz : M.PSD Z) (hf : l.tension Z ≠ ∞) (a) :
    (l.fare Z a).toReal = (l.tension Z).toReal +
      ∑ i, (M.eval (l.slope i) Z + a)^2 * l.F.mass i := by
  rw [h.fare_shift hz, ENNReal.toReal_add hf (by simp),
    ENNReal.toReal_sum (by simp)]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (l.F.mass_nonneg i))

lemma isRawV (hz : M.PSD Z) (i) : IsRaw (fun u : l.F.Cell i => l.s.reg u.val)
    (fun u => l.d Z u.val - l.d Z (l.F.lo i) - M.eval (l.slope i) Z * rk u) :=
  (h.goodV hz i).toIsRaw

lemma tension_scale (hz : M.PSD Z) {a : ℝ} (ha : 0 ≤ a) :
    l.tension (a • Z) = ENNReal.ofReal a ^ 2 * l.tension Z := by
  rw [tension,tension, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ =>
    Eq.trans ?_ ((h.isRawV hz i).fuel_mul ha)
  congr 1
  funext x
  simp only [d,map_smul,smul_eq_mul]
  ring

lemma tension_add (hz : M.PSD Z) {W : M.Sq l.s.slot} (hw : M.PSD W) :
    l.tension (Z + W) ≤ 2 * (l.tension Z + l.tension W) := by
  rw [tension,tension,tension, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ =>
    le_trans (le_of_eq ?_) ((h.isRawV hz i).fuel_add_le (h.isRawV hw i))
  congr 1
  funext x
  simp only [d,map_add]
  ring

lemma tension_zero : l.tension 0 = 0 := by
  simpa using h.tension_scale M.psd_zero (le_refl (0 : ℝ))

lemma from_square (fin : ∀ x, l.tension (M.square x) ≠ ∞) (hz : M.PSD Z) :
    l.tension Z ≠ ∞ := by
  classical
  obtain ⟨x,rfl⟩ := hz.sum_squares
  clear hz
  induction Finset.univ (α := l.s.slot) using Finset.induction_on with
  | empty => simp [h.tension_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_of_le_of_lt
      (h.tension_add (M.psd_square _) (M.psd_sum _ _ fun _ _ => M.psd_square _))
      (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr
        ⟨(fin _).lt_top,ih.lt_top⟩))).ne

lemma thicken (fin : ∀ x, l.tension (M.square x) ≠ ∞) : l.Thick := by
  classical
  refine ⟨h,1,M.pd_one,(h.bounded_iff M.psd_one).mp ?_⟩
  exact h.from_square fin M.psd_one

end Lined

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
