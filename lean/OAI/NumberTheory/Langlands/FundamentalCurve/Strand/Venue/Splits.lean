module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trials
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Live.Pins
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.Peek
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased

/-! Trial scaling with markers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Watch

def plain {v : B.R.Place} (e : v.Eval) : Reader L.H v :=
  ⟨(realizer L).toTMap,(realizer L).rank_eq,e,1,zero_lt_one⟩

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank] [SlopeTensor B.R]
    [∀ v : B.R.Place, v.canSpec.Good] [RangeAPI] [L.H.IsDense]
    {C : Ac.{0}} {V : C → Type} {I : Type} {X : C}

lemma Pins.eval_trial (p : D.Pins)
    {S : Arith} [SlopeTensor S] {v : S.Place} [v.canSpec.Good]
    (i : TMap L.H S) (rank : ∀ X, S.rank (i.g X) = L.H.rank X)
    {c : ℝ} (hc : 0 < c)
    {x : L.Pt} (e : v.Eval)
    (h : ∀ X d, e.trace (i.c X) (c*d) = c * D.trace x X d)
    (d) (F : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    e.trialLen v.canSpec (c*d) (F.seq i.bundleAF) t (fun j => i.g.sub (y j)) (fun j => c * age j) =
      c * D.trialLen x d F t y age := by
  let r : Reader L.H v := ⟨i,rank,e,c,hc⟩
  let s := plain (L := L) (D.eye x)
  have a (X d) : s.ribbon X d = D.trace x X d := by
    simp [Reader.ribbon,s,plain,trace]
  have k : Reader.Peek r s := by
    constructor
    · intro X d
      rw [a,Reader.ribbon]
      exact (div_eq_iff hc.ne').mpr ((h X d).trans (mul_comm ..))
    · intro α d ε ha hd hε
      obtain ⟨g,l,u⟩ := p x ha hd hε
      simp only [a]
      exact ⟨g,(div_eq_iff g.pos.ne').mp l |>.trans (mul_comm ..),(div_le_iff₀' g.pos).mp u⟩
  simpa [Reader.play,r,s,plain,trialLen,realizer] using k.play d F t (fun _ => y) age

variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}

lemma Pins.relay (p : D.Pins)
    [SlopeTensor B'.R] [∀ v : B'.R.Place, v.canSpec.Good]
    (E : Venue M) (i : TMap L.H M.H)
    (rank : ∀ X, M.H.rank (i.g X) = L.H.rank X)
    {c : ℝ} (hc : 0 < c)
    {x : L.Pt} {y : M.Pt} (h : ∀ X d, E.trace y (i.c X) (c*d) = c * D.trace x X d)
    (d) (F : AF C L.H.B) (t : PPTrial V I X)
    (b : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    E.trialLen y (c*d) (F.seq i.bundleAF) t (fun j => i.g.sub (b j)) (fun j => c * age j) =
      c * D.trialLen x d F t b age :=
  (trial_seq i.toAddMap (realizer M).toAddMap _ _ _ F t b _).symm.trans
    (p.eval_trial (i.seq (realizer M).toTMap)
      (fun X => ((realizer M).rank_eq _).trans (rank X)) hc (E.eye y) h d F t b age)

lemma Pins.inlet (p : D.Pins) (P : D.Reads) {v} (c : Cell v) (e) (d)
    (F : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    D.trialLen (D.inlet v e) d F t y age =
      e.trialLen (D.spot v).canSpec d (F.seq (realizer L).bundleAF) t
        (fun j => (realizer L).g.sub (y j)) age := by
  simpa using (p.eval_trial (realizer L).toTMap (realizer L).rank_eq zero_lt_one
    (x := D.inlet v e) e (by intros; rw [P.read c,one_mul,one_mul]) d F t y age).symm

lemma Running.trialLaws [Grid L] [Wind L] (P : D.Running) (p : D.Pins) : D.TrialLaws where
  trialLen_read := p.inlet P.toReads
  trialLen_translate x z d F t y age :=
    p.relay D (gust z).toTMap (rank_gust z) z.scale_pos (P.scale x z) d F t y age
  continuous_trialLen F t := by
    apply P.joint
    intro v c
    simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,p.inlet P.toReads c]
    refine Place.Eval.continuous_trialLen _ _ _ continuous_fst
      (continuous_fst.comp continuous_snd) ?_ ?_
    · intro Y j
      exact (plain (L := L) (v := D.spot v) Classical.ofNonempty).isometry_sub.continuous.comp
        ((continuous_apply _).comp ((continuous_apply _).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    · exact fun _ => (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
