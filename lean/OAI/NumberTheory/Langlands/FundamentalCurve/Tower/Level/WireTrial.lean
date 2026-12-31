module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased
import OAI.NumberTheory.Langlands.TrialBasic
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-! Wire windows follow directly from general trial laws. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Watch Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    [L.CompactLaws]
    [RankQuotients.{0}] [EvalRank] [∀ v, (B.compact v).canSpec.Good]
    (h : (L.horiz false).Valid false)
    {V : B.R.N → Type} {I : Type} {X : B.R.N}

include h

omit [L.CompactLaws] in
theorem wire_eq_trial (x : L.CompactPt) (d) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y) (age) :
    x.wireTrialLen d t y age =
      x.trialLen d (L.horiz false).F.toAF t (fun i => (L.horiz false).cut (y i)) age := by
  have a := trial_based (L.horiz false).realize.toBasedAddMap x.eval (B.compact _).canSpec d t
    (fun i => (L.horiz false).cut (y i)) age
  simp only [h.realize_cut] at a
  exact a.symm

variable [L.TrialLaws] [BasedLiftAPI false]

theorem wireTrialLaws (g : L.D.ScalesDegree) : L.WireTrialLaws where
  wireTrialLen_compactPt v e d t y age := by
    rw [wire_eq_trial h,trialLen_compactPt]
    have a := trial_based (L.horiz false).realize.toBasedAddMap e (B.compact v).canSpec d t
      (fun i => (L.horiz false).cut (y i)) age
    simp only [h.realize_cut] at a
    exact a
  wireTrialLen_translate x z d t y age := by
    rw [wire_eq_trial h (z • x), ← x.trialLen_translate]
    have a := trial_based ((L.D.translate false z).toBasedAddMap.seq (L.horiz false).realize.toBasedAddMap)
      x.eval (B.compact _).canSpec (z.scale*d) t (fun i => (L.horiz false).cut (y i)) (fun i => z.scale * age i)
    have ht {Y} (p : L.D.sub.sys.pred Y) :
        (L.D.translate false z).cut ((L.horiz false).cut p) =
          (L.horiz false).cut (L.D.action.act z p) := g.translate_lifts h z p
    simp only [BasedAddMap.seq_cut,ht,h.realize_cut] at a
    exact a.symm.trans (trial_seq (L.D.translate false z).toAddMap (L.horiz false).realize.toAddMap
      x.eval _ _ (L.horiz false).F.toAF t _ _)
  continuous_wireTrialLen {V} {I} {_} t := by
    simp only [wire_eq_trial h]
    have c Y : Continuous (fun y => ((L.horiz false).cut y :
        Sb (L.H.gen ((L.horiz false).F Y)))) :=
      (L.horiz false).emb.isometry.continuous
    refine (L.continuous_trialLen (L.horiz false).F.toAF t).comp
      (show Continuous (fun p : L.CompactPt × ℝ × (∀ Y, V Y → L.D.sub.sys.pred Y) × (I → ℝ) =>
        (p.1,p.2.1,(fun Y i => (L.horiz false).cut (p.2.2.1 Y i)),p.2.2.2)) from ?_)
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pi (fun Y => continuous_pi (fun i => (c Y).comp
        ((continuous_apply i).comp ((continuous_apply Y).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  wireTrialLen_atTop t y age ε hε := by
    have e : L.genericTrialLen (L.horiz false).F.toAF t (fun i => (L.horiz false).cut (y i)) =
        L.D.sub.sys.len (t.read y Empty.elim) := by
      change _ = rk (t.read (S := L.D.sub.sys.toRawPP) y Empty.elim)
      rw [← (L.horiz false).emb.rk_app,(L.horiz false).emb.toHom.app_read_of t
        (y := fun i => (L.horiz false).cut (y i)) (n := Empty.elim) (fun _ => rfl) (fun i => nomatch i)]
      rfl
    simp only [wire_eq_trial h,← e]
    exact trialLen_atTop _ _ _ _ _ hε

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
