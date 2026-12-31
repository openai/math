module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Send
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Integrated window loss in strict frames
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} [B.R.Spot] [L.WindowDepth]
variable {A C E : L.H.Bundle}

section

variable {U V P Q : B.R.Bundle} {v : B.R.Place} (x : v.Eval)

omit [B.R.NeutralTensor]

lemma seq_strict {f g} (hf : x.Strict U V f) (hg : x.Strict V P g) :
    x.Strict U P (f ≫ₐ g) :=
  x.spot.strict_iff.mpr (le_trans
    (add_nonneg (x.spot.strict_iff.mp hf) (x.spot.strict_iff.mp hg))
    (x.spot.depth_seq ..))

lemma q_conj {f} (hf : x.Strict U V f)
    (i : IsoA U.gen P.gen) (j : IsoA V.gen Q.gen)
    (h : x.Strict U P i.hom) (k : x.Strict V Q j.hom)
    (h' : x.Strict P U i.inv) (k' : x.Strict Q V j.inv) (t) :
    x.q P Q (i.inv ≫ₐ f ≫ₐ j.hom) t = x.q U V f t := by
  have s := seq_strict x hf k
  have r := seq_strict x h' s
  refine le_antisymm ((le_min_iff.mp (x.spot.q_seq h' s t)).2.trans
    (le_min_iff.mp (x.spot.q_seq hf k t)).1) ?_
  have a := ((le_min_iff.mp (x.spot.q_seq h (seq_strict x r k') t)).2.trans
    (le_min_iff.mp (x.spot.q_seq r k' t)).1)
  simpa only [Mor.seq_assoc,j.hom_inv,Mor.seq_aid,i.hom_inv_seq] using a

end

lemma realized_strict (x : L.CompactPt) {f} (hf : A.Strict C f) :
    let m := (L.horiz false).realize
    x.eval.Strict (m.bundle A) (m.bundle C) (m.g.map f) :=
  x.eval.spot.strict_iff.mpr ((x.strictAt_iff f).mp (hf.strictAt x.point))

variable {X Y : L.Spool}
variable {i : Wrap A.inB X} {j : Wrap C.inB Y}

lemma q_spool (x : L.CompactPt) (hi : i.Strict) (hj : j.Strict)
    {f} (hf : A.Strict C f) (t) :
    x.q X.h Y.h (i.inv ≫ₐ f ≫ₐ j.hom) t = x.q A C f t := by
  let m := (L.horiz false).realize
  unfold CompactPt.q
  rw [m.g.map_seq,m.g.map_seq]
  exact q_conj (P := X.ambient) (Q := Y.ambient) x.eval (realized_strict x hf)
    (m.g.iso i) (m.g.iso j)
    (realized_strict (A := A) (C := X.h) x hi.1) (realized_strict (A := C) (C := Y.h) x hj.1)
    (realized_strict (C := A) (A := X.h) x hi.2) (realized_strict (C := C) (A := Y.h) x hj.2) t

variable [SecondCountableTopology T.K]

lemma q_send (x : L.CompactPt) {f} (hf : X.h.Strict Y.h f) (t) :
    L.wires.score.q x.pt t (X.send Y f) = x.q X.h Y.h f t := by
  change L.arrowQ _ _ _ = _
  rw [arrowQ,dite_eq_left x.compact]
  change x.eval.q X.shadow Y.shadow (B.R.ng.map (X.send Y f)) t = _
  rw [← X.traceGen.inv_hom_seq (B.R.ng.map _),← X.trace_send]
  exact q_conj x.eval (realized_strict x hf) X.traceGen Y.traceGen
    (x.eval.spot.strict_integral ⟨X.traceIso.hom,rfl⟩)
    (x.eval.spot.strict_integral ⟨Y.traceIso.hom,rfl⟩)
    (x.eval.spot.strict_integral ⟨_,rfl⟩)
    (x.eval.spot.strict_integral ⟨_,rfl⟩) t

variable [B.R.TotalOnKit]

lemma trace_coffer (x : L.CompactPt) (hi : i.Strict) (hj : j.Strict) (f : Mor A.obj C.obj)
    {t} (ht : 0 < t) :
    L.wires.cokernelLength x t (X.send Y (i.inv ≫ₐ A.map C f ≫ₐ j.hom)) =
      x.trace f.range.quot t := by
  have hf := A.strict_map C f
  have hr : L.wires.size Y.tag = C.rank :=
    Y.size_tag.trans (L.H.rank_iso j).symm
  have s : x.trace C.obj t = C.rank * t := by
    let m := (L.horiz false).realize
    change x.eval.trace (m.bundle C).obj t = _
    rw [x.eval.trace_bundle,max_eq_left ht.le,show (m.bundle C).rank = C.rank from m.rank_eq _]
  unfold Wires.cokernelLength
  erw [q_send x (hi.2.seq (hf.seq hj.1)),q_spool x hi hj hf, x.q_pos hf.rat ht,
    hr,A.im_map,s]
  field_simp
  ring

open Filter

public theorem coffers_of [HaveCompact] [B.Valid] [T.Valid] :
    L.Coffers where
  cash {X Y A C i j f d bill} hi hj hc ht := by
    let V := (L.H.obj.map f).range.quot
    have eq : bill = fun x : L.CompactPt => x.loss V := by
      funext x
      have lim := hc.tends x
      change _ = ⨆ t, ENNReal.ofReal (x.trace V t)
      apply tendsto_nhds_unique lim
      have mono : Monotone (fun t => ENNReal.ofReal (x.trace V t)) :=
        fun _ _ h => ENNReal.ofReal_le_ofReal (x.eval.trace_mono _ h)
      refine (tendsto_atTop_iSup mono).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact congrArg ENNReal.ofReal (trace_coffer (A := A) (C := C) x hi hj (L.H.obj.map f) ht).symm
    refine ⟨ht,?_⟩
    have : IsTorsion V := ht
    change L.H.deg V - L.transverse V = _
    rw [L.transverse_eq, sub_sub_cancel, eq, payoff]
    exact tsum_congr fun v => by
      rw [L.lintegral_loss, ENNReal.toReal_ofReal ((L.isBoundedSize_compactLength v).nonneg V)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
