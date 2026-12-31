module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Fee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Endomorphisms on a spool
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable (X Y : L.Spool)

public abbrev meter := X.h.meter L.scalarHom
public abbrev fee (ℓ : L.H.TorsionLength) : X.End → ℝ := X.h.form.fee L.scalarHom ℓ

public lemma meter_rat (x : X.End) :
    X.meter.rat x ↔ X.h.Rat X.h (KEnd.hom x) := by
  change X.h.form.pole X.h.form (KEnd.hom x) < ⊤ ↔ _
  rw [Form.pole_lt_top, Bundle.bip_form, Bundle.rational_form]
  rfl

public lemma reframe_e : X.h.form.reframe X.e = (L.wire X.tag).form := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨X.link.hom,rfl⟩,⟨X.link.inv,rfl⟩⟩

public lemma down_send (f) :
    L.downArrow (X.send Y f) = X.encode Y f :=
  L.down_liftArrow _

public lemma pole_send (ℓ : L.H.TorsionLength) (f) :
    ℓ.pole (L.wire X.tag).form (L.wire Y.tag).form (L.downArrow (X.send Y f)) =
      ℓ.pole X.h.form Y.h.form f := by
  rw [down_send,← X.reframe_e,← Y.reframe_e]
  exact ℓ.pole_reframe ..

variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running]

@[expose] public def sendEnd : X.End →ₐ[B.k] L.wires.End X.tag :=
  (L.liftEnd X.tag).comp (KEnd.conj _ X.e).toAlgHom

public lemma hom_sendEnd (x) : KEnd.hom (X.sendEnd x) = X.send X (KEnd.hom x) := by
  change KEnd.hom (L.liftEnd _ (KEnd.conj _ X.e x)) = _
  rw [L.hom_liftEnd,KEnd.hom_conj]
  rfl

public lemma rat_sendEnd (x) :
    (L.wires.meter X.tag).rat (X.sendEnd x) ↔ X.meter.rat x := by
  rw [L.wires.meter_rat,X.hom_sendEnd,X.meter_rat]
  exact X.rat_send _ _

public lemma height_send {f} (hf : X.h.Rat Y.h f) :
    L.wires.height (X.send Y f) =
      (X.h.form.pole Y.h.form f).toReal := by
  have hg := (X.rat_send Y _).mpr hf
  have h := X.pole_send Y L.H.degLength f
  rw [degLength_pole,degLength_pole] at h
  rw [← h]
  exact ((congrArg ENNReal.toReal (L.boiler_valid.pole hg)).trans
    (ENNReal.toReal_ofReal (L.wires.score.height_nonneg hg))).symm

public lemma height_sendEnd {x} (hx : X.meter.rat x) :
    (L.wires.meter X.tag).height (X.sendEnd x) = X.meter.height x := by
  rw [L.wires.meter_height,X.hom_sendEnd,X.size_tag]
  exact congrArg (· / _) (X.height_send X ((X.meter_rat x).mp hx))

public lemma fee_sendEnd (ℓ : L.H.TorsionLength) (x : X.End) :
    L.boiler.fee ℓ (KEnd.hom (X.sendEnd x)) = X.fee ℓ x := by
  rw [X.hom_sendEnd, Wires.Boiler.fee, X.size_tag]
  exact congrArg (fun y => y.toReal / _) (X.pole_send X ℓ _)

public lemma sendEnd_injective : Function.Injective X.sendEnd := by
  intro _ _ h
  apply KEnd.hom.injective
  apply X.send_injective X
  rw [← X.hom_sendEnd,← X.hom_sendEnd,h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
