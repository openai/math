module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberObs
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.TrialBasic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-! Trial length compatibility with change of base. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch

open ArithmeticIntersections Arith

variable {C : Ac.{0}}

private def across {D : Ac.{0}} (S : PP D) {F G : AF C D} (i : AI F G) :
    (S.pull F).Hom (S.pull G) where
  app {X} := S.map (i.app X).hom
  app_top {X} := map_top (S.iso (i.app X))
  app_bot {X} := S.map_bot _
  app_sup _ _ := S.map_sup _ _ _
  app_inf {X} := map_inf (S.iso (i.app X))
  app_map {X Y} f p := by
    change S.map _ (S.map _ _) = S.map _ (S.map _ _)
    rw [← S.map_seq, ← S.map_seq,i.natural]
  app_pre {X Y} f p := by
    change S.map _ (S.pre _ _) = S.pre _ (S.map _ _)
    rw [S.map_hom,S.map_hom, ← S.pre_seq, ← S.pre_seq]
    exact congrArg (fun g => S.pre g p) (i.symm.natural f).symm

variable {R S : Arith} {V : C → Type} {I : Type} {X : C}
    {F : AF C R.B} {G : AF C S.B}

theorem trial_based [RankQuotients.{0}] [EvalRank] (m : BasedAddMap F G)
    {v : S.Place} (e : v.Eval) (s : Specialization v) [s.Good] (d)
    (t : PPTrial V I X) (x : ∀ {X}, V X → Sb (R.gen (F X))) (age) :
    e.trialLen s d (F.seq m.bundleAF) t (fun i => m.g.sub (x i)) age =
      e.trialLen s d G t (fun i => m.cut (x i)) age := by
  rw [Place.Eval.trialLen_eq_len_trial,Place.Eval.trialLen_eq_len_trial,
    ← RawPP.Length.map_iso_hom _ (m.iso.app X)]
  refine congrArg _ ((across _ m.iso).app_read_of t (fun {Y} i => ?_) (fun {Y} i => ?_))
  · exact ((e.obs s (-d) 0).sp_map_iso (m.iso.app Y) (m.g.sub (x i))).symm
  · exact PP.Mark.iso (e.mark _ _ _) (m.iso.app Y)

private def plain (m : AddMap R S) (F : AF C R.B) :
    BasedAddMap F (F.seq m.bundleAF) :=
  ⟨m,.refl _⟩

private theorem plain_cut (m : AddMap R S) (F : AF C R.B) (x : Sb (R.gen (F X))) :
    (plain m F).cut x = m.g.sub x := by
  change (S.gen.map (aid _)).push _ = _
  rw [S.gen.map_aid,Mor.aid_push]
  rfl

theorem trial_seq [RankQuotients.{0}] [EvalRank] {T : Arith}
    (m : AddMap R S) (n : AddMap S T)
    {v : T.Place} (e : v.Eval) (s : Specialization v) [s.Good] (d) (F : AF C R.B)
    (t : PPTrial V I X) (x : ∀ {X}, V X → Sb (R.gen (F X))) (age) :
    e.trialLen s d (F.seq (m.seq n).bundleAF) t (fun i => (m.seq n).g.sub (x i)) age =
      e.trialLen s d ((F.seq m.bundleAF).seq n.bundleAF) t (fun i => n.g.sub (m.g.sub (x i))) age := by
  have a := trial_based ((plain m F).seq (plain n _)) e s d t x age
  simp only [BasedAddMap.seq_cut,plain_cut] at a
  exact a

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
