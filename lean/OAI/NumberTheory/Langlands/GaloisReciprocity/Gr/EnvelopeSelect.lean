module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Envelope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View.Regular.ViewOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Many
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EdgeSamples
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Successful bin selections from an envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter _root_.MeasureTheory
open scoped Topology

private theorem measurable_cost {A : Base} [A.R.Coherent]
    (v : View A) (w : ℝ) (F : Score (v.Cut w)) :
    Measurable (fun t => v.cost w (F.ge t)) := by
  borelize (v.Cut w)
  have hg : Measurable F.ge :=
    measurable_of_countable_not_continuousAt (rank_countable_discont F.ge_antitone)
  exact measurable_const.mul (((Arith.Coherent.usc _).measurable.comp hg).neg)

namespace Envelope

variable {I : Type} {A : I → Base} [∀ i, (A i).R.Coherent]
variable {V : ∀ i, View (A i)} {N : I → Type}
  [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)]

variable {E : Envelope V} {U : UFrame I} {Y : ∀ i, Score (N i)} {b : I → Bins}
  {w u : ℝ}

private def Fits (E : Envelope V) (U : UFrame I) (w : ℝ) (b : I → Bins) : Prop :=
  ∀ᶠ i in U.f, (b i).Fits (E.y w i)

private theorem Admits.source {f : Arrows V w u}
    (hf : E.Admits U w u f)
    (hw : E.Fits U w b) (hu : E.Fits U u b) :
    (E.source Y b).Admits U w u f := by
  refine ⟨hf.src, hf.dst, ?_⟩
  filter_upwards [hf.le, hw, hu] with i hi hwi hui j
  simp only [Envelope.source, hwi.stair_eq, hui.stair_eq]
  exact hi _

theorem Selected.admits (h : E.Selected U Y b) {f : Arrows V w u}
    (hf : E.Admits U w u f) : (E.source Y b).Admits U w u f :=
  hf.source (h.fit hf.src) (h.fit hf.dst)

private structure Good (E : Envelope V) (U : UFrame I) (Y : ∀ i, Score (N i))
    (w : ℝ) (b : I → Bins) : Prop where
  fit : E.Fits U w b
  hist : Tendsto (fun i =>
    ∑ j, ((V i).c * rk ((b i).stair (E.y w i) j) - rk ((Y i).ge ((b i).edge j)) * w))
      U.f (𝓝 0)
  cost : Tendsto (fun i => ∑ j, (V i).cost w ((b i).stair (E.y w i) j)) U.f (𝓝 0)

variable (hv : ∀ᶠ i in U.f, (V i).Regular)
include hv

private theorem zero : Good E U Y 0 b := by
  constructor
  · filter_upwards [hv] with i hi
    exact ⟨hi.bot_zero _, (hi.bot_zero _).trans (hi.bot_zero ⊤).symm⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with i hi
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [hi.bot_zero ((b i).stair (E.y 0 i) j), Sb.rk_bot, mul_zero, mul_zero, sub_self]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with i hi
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [hi.bot_zero ((b i).stair (E.y 0 i) j)]
      simp [View.cost]

variable (he : E.Valid U Y)
include he

private theorem many_cost (hw : 0 < w) :
    ∀ᶠ b in Bins.many U, Tendsto (fun i =>
      ∑ j, (V i).cost w ((E.y w i).ge ((b i).edge j))) U.f (𝓝 0) := by
  refine many_ereal (fun i t => (V i).cost w ((E.y w i).ge t))
    (hv.mono fun i hi _ => hi.cost_nonneg hw.le _)
    (.of_forall fun _ => measurable_cost ..) ((he.cost hw).congr ?_)
  intro i
  simp_rw [View.cost, EReal.toENNReal_mul (EReal.coe_nonneg.mpr (V i).cpos.le),
    EReal.real_coe_toENNReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

variable [∀ i, CutOK (N i)]

private theorem many_hist (hw : 0 < w) :
    ∀ᶠ b in Bins.many U, Tendsto (fun i =>
      ∑ j, ((V i).c * rk ((E.y w i).ge ((b i).edge j)) - rk ((Y i).ge ((b i).edge j)) * w))
      U.f (𝓝 0) := by
  let p := fun i t => (V i).c * rk ((E.y w i).ge t) - rk ((Y i).ge t) * w
  have hp : ∀ᶠ i in U.f, Integrable (p i) ∧
      ∫ t, p i t = (V i).c * (E.y w i).mean - w * (Y i).mean := by
    filter_upwards [hv, he.prob, he.bound, he.bounded hw] with i hi hm hg hf
    exact mean_difference hf.l2.l1 hg.l2.l1 (by rw [hi.mass hw.le, hm, one_mul])
  refine many_real p ((he.lower hw).mono fun i hi t => sub_nonneg.mpr (hi t)) (hp.mono fun _ h => h.1) ?_
  intro ε hε
  filter_upwards [hp, he.mean hw ε hε] with i hi hm
  rw [hi.2]
  linarith

private theorem many_good (w : ℝ) :
    ∀ᶠ b in Bins.many U, 0 ≤ w → Good E U Y w b := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · exact .of_forall fun _ h => (hw.not_ge h).elim
  · exact .of_forall fun _ _ => zero hv
  filter_upwards [many_fits (he.bounded hw), many_hist hv he hw, many_cost hv he hw]
    with b hb hh hc _
  refine ⟨hb, hh.congr' ?_, hc.congr' ?_⟩ <;>
    filter_upwards [hb] with i hi <;> simp only [hi.stair_eq]

theorem Valid.many_selected :
    ∀ᶠ b in Bins.many U, E.Selected U Y b := by
  filter_upwards [Bins.many_forall Cardinal.mk_real.le (many_good hv he),
    many_fits he.bound, Bins.many_mesh U] with b hg hf hm
  refine ⟨he, hf, fun h => (hg _ h).fit, hm, ?hop, ?clear, fun h => (hg _ h).hist, ?box⟩
  case hop =>
    intro p u w hu hw
    apply Admits.source _ (hg _ (hu.trans hw)).fit (hg _ hu).fit
    rcases hu.eq_or_lt with rfl | h
    · refine ⟨hw, le_rfl, ?_⟩
      filter_upwards [hv] with i hi t
      exact (hi.bot_zero _).trans_le bot_le
    exact he.hop p h hw
  case clear =>
    intro w hw ε hε
    exact (hg _ hw).cost.eventually (ge_mem_nhds (EReal.coe_pos.mpr hε))
  case box =>
    intro w D hw hlen
    filter_upwards [(hg _ (D.mass_pos.trans hw).le).fit, he.box D hw hlen] with i hf hi j
    simp only [source, hf.stair_eq]
    exact hi _

end Envelope

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
