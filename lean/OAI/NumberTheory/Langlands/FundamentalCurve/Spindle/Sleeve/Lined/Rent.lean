module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Mount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Interference
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdHeat

/-!
# Remainder cost on real probes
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
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

open Entangle

namespace Sleeve.Lined
variable {X : C} {l : Sleeve S X}
variable {ι : Type} [Fintype ι]
variable (h : l.Lined) (p : Frame M ι l.s.slot)

lemma rent_probe (x y) : h.rentL p (probe 0 x) (probe 0 y) = l.due (p x) (p y) := by
  have m : M.focus p (mix 0 x y) = duo (p x) (p y) := by rw [M.focus_mix,duo_eq]
  simp only [rentL,rent,Form.add_app,Form.sub_app,cross_probe, ite_eq_left,Chart.g_apply,h.srcFee,
    Stage.chargeForm_apply,M.focus_probe,m,ModeAlg.kappa,due,charge,sq,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm _ (M.a⁻¹), ← Finset.mul_sum]
  unfold Sheet.euler; abel

lemma rent_one (x b y) : h.rentL p (probe 1 x) (probe b y) = 0 := by
  simp [rentL,rent,Chart.g_apply,h.srcFee,Stage.chargeForm_apply]
  simp [Stage.euler,← M.costPairing_apply]

lemma qualifies {H : S.Horizons} (th : l.Thick) (pin : H.Pinned Booth.laws) :
    (h.mount p).Good l.F where
  reg := h.grade p
  finite A hA := by
    have k := M.psd_focus p hA
    rw [h.width_mounted]
    exact h.fare_ne_top k (th.safe_V pin k) _

end Sleeve.Lined

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
