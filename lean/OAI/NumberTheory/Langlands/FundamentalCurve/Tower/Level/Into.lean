module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Image
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# The Level embedding
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Shadow ED Forms
open scoped Ac InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

public theorem engine_tensorial [SecondCountableTopology T.K] [L.Running] :
    L.engine.Tensorial := by
  intro X Y
  refine ⟨IsoA.refl _, (Arith.Form.reframe_refl _).trans (Running.form_tensor X Y), ?_⟩
  intro f g
  erw [IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq]
  rfl

variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running] [L.Outlook] [L.Stock]

theorem echoed (hc : L.engine.Calibrated B.heightScalar)
    (hs : L.hScalar.StrictFraming L.scalarHom) :
    L.engine.Echoes B.heightScalar L.height (fun w z => (L.hPull z w).val) := by
  intro v ε he
  obtain ⟨d,_,D,a,w,hw,hd,hcst⟩ := Outlook.efficient v he
  obtain ⟨P,X,g,C,p,σ,hp,hx,hg,h,-,hσ⟩ := L.exists_mount Outlook.valid hs hw.horizontal
  have sp : 0 < brank (L.wire P).inB := lt_of_lt_of_eq zero_lt_one hp.symm
  have sz : 0 < L.wires.size X := by rw [L.size_wire, hx]; exact hw.horizontal.pos
  obtain ⟨hecho,heq⟩ := L.echo_q_of_strict hc (a := a) (Outlook.spect hw sp) sz hσ hg h
  refine ⟨w, X, _, _, _, hecho, hd, ?_⟩
  erw [heq,Outlook.gram_spect hw.horizontal sp]
  exact hcst

variable [HaveFrameCalibration] [HaveStrictFraming] [HaveVisible] [HavePricing]
variable [B.R.Coherent] [Uncountable B.k] [B.model.Pencils] [Points.HeightAPI B.k]

public theorem intoStable
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    (hw : L.frame.WireStable (L.score.meter B.k)) :
    L.HasToSt := by
  have hv : B.heightScalar.Valid := Outlook.ambient_valid (L := L)
  have hp : ∀ X, 0 < L.wires.size X → (L.wires.meter X).Priced :=
    fun _ => L.pricedWire L.priced
  have hc : L.engine.Calibrated B.heightScalar := HaveFrameCalibration.engine hv L.engine_valid hp
  exact ⟨hc, HaveVisible.engine hv L.engine_valid L.engine_tensorial he hc
    (fun X hx => (hp X hx).regular) hw,
    L.echoed hc (HaveStrictFraming.arith Outlook.valid (L.hScalar_eq he))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
