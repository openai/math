module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lands
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.End
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BoilerPrices
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Pres
import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Placing spools in the generic pool
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

public section

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running]


@[expose] def Placed (X : L.Spool) (g : X.End →ₐ[B.k] B.model.R) : Prop :=
  ∃ f, L.frame.Lands f ∧ g = f.comp X.sendEnd

lemma send_embeds (X : L.Spool) :
    X.meter.Embeds (L.wires.meter X.tag) X.sendEnd where
  rat {x} := X.rat_sendEnd x
  height := X.height_sendEnd
  unit {x} hx := by
    have i := (Mor.isUnit_iff _).mp (show IsUnit (KEnd.hom (X.sendEnd x)) from hx)
    have r : L.wires.score.rank (KEnd.hom (X.sendEnd x)) = L.wires.size X.tag :=
      L.wires.rank_iso i.iso
    rw [X.hom_sendEnd,X.rank_send,X.size_tag] at r
    exact (Mor.isUnit_iff (KEnd.hom x)).mpr ((len_faithful _).isIso_iff.mpr ⟨r,r⟩)

namespace Placed
variable {X Y : L.Spool} {f : X.End →ₐ[B.k] B.model.R}

lemma pos (h : X.Placed f) : X.Pos := by
  obtain ⟨_,g,-⟩ := h
  exact g.pos.trans_eq X.size_tag

lemma injective (h : X.Placed f) : Function.Injective f := by
  obtain ⟨_,g,rfl⟩ := h
  have : Scores.Play (W := L.wires.Live) B.model L.score := CoreScores.play (L := L)
  exact (g.injective L.frame_good).comp X.sendEnd_injective

lemma embeds (h : X.Placed f) : X.meter.Embeds (L.score.meter B.k) f := by
  obtain ⟨_,g,rfl⟩ := h
  have u := X.send_embeds
  have : Scores.Play (W := L.wires.Live) B.model L.score := CoreScores.play (L := L)
  have v := g.embeds L.frame_good
  exact ⟨fun h => u.unit (v.unit h), v.rat.trans u.rat,
    fun h => (v.height (u.rat.mpr h)).trans (u.height h)⟩

section
variable {a : (X.tensor Y).End →ₐ[B.k] B.model.R}

lemma wr (h : (X.tensor Y).Placed a) (hy : Y.Pos) : X.Placed (a.comp (X.wr Y)) := by
  obtain ⟨g,hg,rfl⟩ := h
  refine ⟨_,hg.left (hy.trans_eq Y.size_tag.symm), ?_⟩
  apply AlgHom.ext
  intro x
  refine congrArg g (KEnd.hom.injective ?_)
  change KEnd.hom ((X.tensor Y).sendEnd (X.wr Y x)) = KEnd.hom (X.sendEnd x) ▷ₐ Y.tag
  rw [hom_sendEnd,hom_sendEnd]
  exact X.send_wr ..

lemma wl (h : (X.tensor Y).Placed a) (hx : X.Pos) : Y.Placed (a.comp (X.wl Y)) := by
  obtain ⟨g,hg,rfl⟩ := h
  refine ⟨_,hg.right (hx.trans_eq X.size_tag.symm), ?_⟩
  apply AlgHom.ext
  intro x
  refine congrArg g (KEnd.hom.injective ?_)
  change KEnd.hom ((X.tensor Y).sendEnd (X.wl Y x)) = X.tag ◁ₐ KEnd.hom (Y.sendEnd x)
  rw [hom_sendEnd,hom_sendEnd]
  exact Y.send_wl ..
end

lemma perp [L.TransversePrices] (h : X.Placed f) (x : X.End) (hx : X.meter.rat x) :
    L.transverseFee (f x) = X.fee L.transverse x := by
  obtain ⟨f,g,rfl⟩ := h
  obtain ⟨w,Y,i,p,hi,hf⟩ := g
  have hr : L.wires.score.rat (KEnd.hom (X.sendEnd x)) := (X.rat_sendEnd x).mpr hx
  have hs := (L.wires.whisker Y p).rat hr
  rw [AlgHom.comp_apply,hf,L.agrees_transverseFee w _ ((L.wires.transport hi hi).rat hs),
    L.boiler_valid.fee_conj L.transverse_tariff hi hs,
    L.boiler_valid.fee_whisker L.boiler_tensorial L.transverse_tariff p hr,
    X.fee_sendEnd]

end Placed
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
