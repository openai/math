module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trials
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Wind
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-! Trial laws on the wire syntax. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Watch

variable [RankQuotients.{0}] [EvalRank] [∀ v : B.R.Place, v.canSpec.Good]
    {V : B.R.N → Type} {I : Type} {X : B.R.N}
    [ResolutionAPI false]

private lemma wire {v : B.R.Place} (e : v.Eval) (d : ℝ) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    e.trialLen v.canSpec d B.R.nIncl t (fun i => L.D.sub.incl (y i)) age =
      e.trialLen v.canSpec d ((L.horiz false).F.toAF.seq (realizer L).bundleAF) t
        (fun i => (realizer L).g.sub ((L.horiz false).cut (y i))) age := by
  have a := trial_based (realizer L).toBasedAddMap e v.canSpec d t
    (fun i => (L.horiz false).cut (y i)) age
  simp only [realizer,(horiz_valid L).realize_cut] at a
  exact a.symm

lemma wire_eq_trial (x : L.Pt) (d) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    D.wireTrialLen x d t y age =
      D.trialLen x d (L.horiz false).F.toAF t (fun i => (L.horiz false).cut (y i)) age :=
  wire ..

lemma TrialLaws.wireTrialLaws [Wind L] (P : D.TrialLaws) : D.WireTrialLaws where
  wireTrialLen_read c e d t y age := by
    rw [wire_eq_trial,P.trialLen_read c]
    exact (wire ..).symm
  wireTrialLen_translate x z d t y age := by
    rw [wire_eq_trial (z • x), ← P.trialLen_translate]
    have a := trial_based ((L.D.translate false z).toBasedAddMap.seq (L.horiz false).realize.toBasedAddMap)
      (D.eye x) (D.spot _).canSpec (z.scale*d) t (fun i => (L.horiz false).cut (y i)) (fun i => z.scale * age i)
    have ht {Y} (p : L.D.sub.sys.pred Y) :
        (L.D.translate false z).cut ((L.horiz false).cut p) =
          (L.horiz false).cut (L.D.action.act z p) := (Wind.law (L := L)).lifts z p
    simp only [BasedAddMap.seq_cut,ht,(horiz_valid L).realize_cut] at a
    exact a.symm.trans (trial_seq (L.D.translate false z).toAddMap (L.horiz false).realize.toAddMap
      (D.eye x) _ _ (L.horiz false).F.toAF t _ _)
  continuous_wireTrialLen {V} {I} {_} t := by
    simp only [wire_eq_trial]
    have c Y : Continuous (fun y => ((L.horiz false).cut y :
        Sb (L.H.gen ((L.horiz false).F Y)))) :=
      (L.horiz false).emb.isometry.continuous
    refine (P.continuous_trialLen (L.horiz false).F.toAF t).comp
      (show Continuous (fun p : L.Pt × ℝ × (∀ Y, V Y → L.D.sub.sys.pred Y) × (I → ℝ) =>
        (p.1,p.2.1,(fun Y i => (L.horiz false).cut (p.2.2.1 Y i)),p.2.2.2)) from ?_)
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pi (fun Y => continuous_pi (fun i => (c Y).comp
        ((continuous_apply i).comp ((continuous_apply Y).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
