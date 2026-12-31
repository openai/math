module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Emitter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Shine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.QuoteLamp
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.BlochKato.Rect
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Quote as world price on a parent packet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)


open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

/-- Reader for lamp cell. -/
abbrev read {F : GField} (i : b.Lamp F) : b.J := b.reader F i.1

/-- Active predicates on lamp patches. External scores in section orientation. -/
def glow (p : Pack) (x : b.Lamp (C.F n) → Score2 W.Ext)
    (a θ : ℝ) (f : ℝ → ℝ) : W.mega.space.pred Mat.one :=
  ⨆ i, ⨆ t,
    W.stage.slot p (.single 0 ((a * (θ + f t)).toNNReal • (b.patch C n i).toProfile)) ⊓
      W.fresh.emb (OrderDual.ofDual ((x i).ge (-t)))

variable [HaveMarker]

/-- Thermal scores on external unit, for placement p. -/
def waves (heat : Heat W.Ext) (d : PosReal) {M : ℕ} (q : Mark.Place (b.row n M))
    (i : b.Lamp (C.F n)) : Score2 W.Ext :=
  (heat.ambient.eval q (((b.tag n (b.read i)).pilot M d).state _)).val

namespace Panels.Aligned

open Analysis.Langlands

open _root_.MeasureTheory ProbabilityTheory

variable {W b} {heat : Heat W.Ext} {d : PosReal} {M : ℕ}
  [E.R.Ambient] {Z : b.Panels s}

lemma emb_waves (hz : Z.Aligned W heat d) (hm : 0 < M)
    (q : Mark.Place (b.row n M)) (i : b.Lamp (C.F n)) (t) :
    W.fresh.emb (OrderDual.ofDual ((b.waves W heat d q i).ge (-t))) =
      W.marker.putCut q ((Z n M (b.read i)).ge t) := by
  rw [waves,hz.align hm (b.read i),neg_neg]
  apply congrArg
  let x := Z n M (b.read i)
  have e : x.law = gaussianReal 0 1 := (hz.basic hm).law _
  have : NullSingletonClass x.law := by
    rw [e]; exact nullSingletonClass_gaussianReal (by positivity)
  refine eq_of_le_of_rk_ge (x.gt_le_ge _) ?_
  rw [← x.law_real_Ici,← x.law_real_Ioi,measureReal_def,measureReal_def,
    measure_congr Ioi_ae_eq_Ici]

variable [Annuli.Pricer] [Port.Observe]

theorem gauge_glow (hz : Z.Aligned W heat d) (ha : W.Aligned)
    (hb : b.Valid) (hd : b.Descends C.mask (C.F n) n)
    (hs : s.spindle.Valid E.pal Set.univ 1) (hm : 0 < M)
    (p : Pack) (q : Mark.Place (b.row n M)) (a θ : ℝ) (f : ℝ → ℝ) :
    p.size * (W.stage.gauge 0 (b.glow W p (b.waves W heat d q) a θ f)).toReal =
      quote s.spindle (b.bars (C.F n)) (Z.passive n M) a θ p.size f := by
  have pull (i) (c : NNReal) :
      c • (b.patch C n i).toProfile =
        (c • (b.note _ i).toProfile).pull (C.label n) := by
    ext
    rw [Profile.smul_apply,Profile.pull_apply,Profile.smul_apply,
      Age.toProfile_apply (hb.patch_compact C n _),Age.toProfile_apply (hb.note_compact _ _)]
    rfl
  rw [hb.quote_lamp (hs := ((hs.holds p.size_pos.le).active (Set.mem_univ _)).toIsSlots)
    (hd := hd) (ht := hz.tag hm)]
  let v : b.Lamp (C.F n) × ℝ → Profile (C.A n) := fun u =>
    (a * (θ + f u.2)).toNNReal • (b.note _ u.1).toProfile
  let y := fun u : b.Lamp (C.F n) × ℝ => (Z n M (b.read u.1)).ge u.2
  have h := congrArg ENNReal.toReal (W.gauge_rect ha hs.shaft p q v y)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal p.size_pos.le,
      iSup_prod] at h
  conv_rhs at h => rw [iSup_prod]
  simp only [glow,hz.emb_waves hm,pull]
  exact h

end Panels.Aligned
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
