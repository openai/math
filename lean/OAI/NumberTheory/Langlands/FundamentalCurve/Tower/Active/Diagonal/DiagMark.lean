module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.AddressMark

import OAI.NumberTheory.Langlands.TrialBasic

/-!
# Integrated formula for actual box windows

Compute degree also for expressions with variable markers, by the same
integral over addresses.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]
  {y : J} {e : T.Active y} (d : e.Diagonal)
  (i : J) (hi : i ≠ y) (U : Profile.Cell T.K) (hU : 0 < U.size) (s : ℝ)
  {X} {V : B.R.N → Type} {I : Type} (t : PPTrial V I X)
  (x : ∀ {Y}, V Y → (T.prod J).pred Y) (age : I → Profile T.K)

@[expose] def boxTrial : ((d.box i hi U hU).redPP (-s) 0).pred (e.F X) :=
  let v := d.box i hi U hU
  t.read (S := (v.redPP (-s) 0).toRawPP.pull e.F.toAF)
    (fun a => v.canSpec.ppSp (-s) 0 (e.emb (x a)))
    (fun {Y} j => (v.reduce (-s) 0).sub ((d.lines i hi).mask (age j) (e.F Y)))

variable [e.R.TraceKit]
  [SecondCountableTopology T.K]
  [HaveDiagActual]

theorem Q_boxTrial (ζ : (d.box i hi U hU).Eval) :
    ζ.Q (-s) 0 (d.boxTrial i hi U hU s t x age) =
      (e.evalRead ζ s).trial t x (fun j => (d.lines i hi).depth ζ (age j)) := by
  let L := d.lines i hi
  exact ((ζ.Q (-s) 0).toHom.pull e.F.toAF).app_read_of t (fun _ => rfl)
    (fun _ => L.Q_mask (L.address ..) ζ (-s) 0 _ _)

variable [B.Valid] [T.Valid] [e.Valid] [d.Good]

theorem len_boxTrial (ζ : (d.box i hi U hU).Eval) :
    ζ.len (Sb.obj (d.boxTrial i hi U hU s t x age)) =
      (T.diagRead y i (d.addr ζ) s).val t x
        (fun j => (d.lines i hi).depth ζ (age j)) := by
  rw [← (d.evalLaws ζ).same]
  exact ((ζ.Q (-s) 0).len_app _).symm.trans
    (congrArg (fun p => (ζ.chamber (-s) 0).len p) (d.Q_boxTrial i hi U hU s t x age ζ))

theorem deg_boxTrial [Countable I] :
    e.R.deg (Sb.obj (d.boxTrial i hi U hU s t x age)) =
      ∫ z in (U : Set _), (T.diagRead y i z s).val t x
        (fun j => age j z) ∂kappa T.K := by
  have h := (d.lines i hi).address U hU
  refine h.deg ?_ ((d.box i hi U hU).isLocal_red_obj _) ?_
  · have hc : Continuous (fun z : T.Z × (I → ℝ) =>
        (T.diagRead y i z.1 s).val t x z.2) :=
      ((T.diagLaws hi).continuous_val t).comp
        (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
    have hm : Measurable fun z => (z, fun j => age j z) :=
      measurable_id.prodMk (Measurable.of_eval (fun j => (age j).measurable))
    exact (hc.measurable.comp hm).aemeasurable
  · filter_upwards [ae_all_iff.mpr (fun j => h.depth_ae (age j))] with ζ hζ
    exact (d.len_boxTrial i hi U hU s t x age ζ).trans (congrArg _ (funext hζ))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
