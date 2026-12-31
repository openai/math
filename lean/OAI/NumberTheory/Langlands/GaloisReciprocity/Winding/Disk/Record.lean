module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Tape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.DriveAPI.Drive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Velocity
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Path
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.RampPrism
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Flow realizes raw tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed Arith
open scoped _root_.NumberField

variable {p : Nat.Primes} {K : GField} {b : ℝ}

open BLine

private lemma path_reg {U : Set (Paper p)} {y} (h : Path U y) (hU : IsOpen U)
    {S : Study (Ground p)} (hS : Course S) : S.WRegOn U y := by
  induction h with
  | const => exact Study.wRegOn_const _
  | monomial c n hb =>
    have h : S.RegOn U (fun z => c*z^n) :=
      (Study.regOn_const c).mul ((hS.coord.pow n).mono (Set.subset_univ U))
    refine h.cpTeich ((Set.subset_univ U).trans hS.domain.3) ?_
    obtain ⟨r,hr,h⟩ := hb
    intro x hx
    filter_upwards [tendsto_pt_cn x (hU.mem_nhds hx)] with z hz
    exact (h z hz).trans hr.le
  | add _ _ ih ik => exact ih.add ik

variable [HaveSun] {B : Base} {T : PlaceTower} {s : Spindle B.R}
    {d : Flow B s} {w : ℝ} {e : (B.prime p).Eval} {ι : K →+* Cp p}
    {hx : 0 < (s.X w).rank} {I : RowInk e ((s.X w).row hx)}
    {J : FBand b} {c : ℝ}

private lemma flow_draws {r : Request K} (ok : Flow.Allowed B T w e ι r)
    (hw : Wet (d.marking T) I) (hc : 0 < c) :
    Draws I (fun y => swing J c ((d.stream w p ι r).display e hx y)) := by
  obtain ⟨S,hS,hi⟩ := hw
  intro U y h a hU hy hh ha
  obtain ⟨δ,hδ,hth⟩ := hy.thick
  let L : Cue p := ⟨y,fun z => volts J (h z) c⟩
  have harm : HarmOn U L.t := by
    simpa only [L,volts,mul_comm (J.lower * _)] using hh.const_mul (J.lower * (2*c))
  let W : Scope := ⟨δ,hδ,volts J (max 1 a) c,
    volts_pos J (zero_lt_one.trans_le (le_max_left ..)) hc,∅⟩
  have hL : L.Good S U W := by
    refine ⟨path_reg hy hU hS,harm,fun hz => hth _ hz,?_⟩
    have ht := (mul_pos J.lower_pos (mul_pos zero_lt_two hc)).le
    intro z hz
    exact ⟨mul_nonneg (ha _ hz).1 ht,
      mul_le_mul_of_nonneg_right ((ha _ hz).2.trans (le_max_right ..)) ht⟩
  have hgen := d.visible ok hx W (hS.domain.mono hU (Set.subset_univ _)) hL
  exact hi.shift_input hU hgen harm.neg

variable [B.R.Full] [EvalRank] {i : K.G} {π : 𝓞 K}

private lemma flow_blade (good : (s.target w p (ask i π J c)).Good)
    (hc : 0 < c) (k j) {t : ℝ} (ht : 0 < t) :
    Blade ((B.prime p).canSpec.prismEval e ((s.X w).row hx)) (s.slot w K) p J c k j t
      (swing J c (fun a => ⟨((s.target w p (ask i π J c)).ramp k j).pt e hx a⟩) t) := by
  have := BTMetric.rankCC (e.Total ((s.X w).row hx))
  let u := (s.target w p (ask i π J c)).ramp k j
  have hu : u.Good := good.ramp k j
  have hl := J.lower_pos
  have hv := volts_pos J ht hc
  have h := (hu.sends_eval e hx hv.le).addConst (-volts J t c)
  refine ⟨⟨_,h.l2⟩,h,?_,?_⟩
  · have hb := ((u.scale_range hv.le).addConst (-volts J t c)).2
    rw [add_neg_cancel] at hb
    exact hb
  intro a ha hac
  have hz : 1 - a / (2*c) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩
  dsimp only
  rw [Score.ge_addConst,Score.ge_scale _ hv,
    show (-(t*(J.lower*a)) - -volts J t c) / volts J t c = 1 - a / (2*c) by
      unfold volts; field_simp; ring, hu.ge hz]
  change s.slot w K ((ask i π J c).level p k j _) = _
  simp only [Request.level,Request.leg,ask,zero_add]
  rw [show 2*c - 2*c*(1 - a/(2*c)) = a by field_simp; ring]
  rfl

lemma flow_beam [BoxBranchAPI] [BT.AptAPI.{0}]
    (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T) (hj : (d.marking T).JointAt p)
    (hw : Wet (d.marking T) I)
    {C : Crown p K.G} {E} (sh : Sheet C i ι π E)
    (hm : B.Matches T e ι)
    {u f j} (hr : Rotor u C i ι π E f j) (hf : Fits p K w J c) :
    ∃ r g, Beam ((B.prime p).canSpec.prismEval e ((s.X w).row hx)) (s.slot w K)
      C I J c u f j r g := by
  have := BTMetric.rankCC (e.Total ((s.X w).row hx))
  have ok : Flow.Allowed B T w e ι (ask i π J c) := ⟨hm,hf.ask i π,_,sh.uniform⟩
  have full := hd.fulfills hs ok
  have hS : ∃ S : Study (Ground p), S.Domain Set.univ :=
    ⟨_,hw.choose_spec.1.domain⟩
  refine ⟨_,_,Tape.beam {
    zero := (d.stream w p ι (ask i π J c)).display_zero e hx
    draws := flow_draws ok hw hf.pos
    geo := Flow.ray hj ok hx hS
    velocity := ?_
    blade := fun k j _ => flow_blade full.good hf.pos k j
    close := fun hy hz ht hc hq => Weight.ext (full.close hy hz ht hc hq)
    hit := fun hy ht he hq => Weight.ext (full.hit hy ht he hq)
  } hf sh hr⟩
  intro y hy
  simpa [ask,Request.area] using hd.velocity hs hj ok hx hS hy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
