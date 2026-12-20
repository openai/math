/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Ends
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Chain
public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Finish

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo

/-- Lift of a raw step to the tangent. -/
structure Step (f : Focus V.unitView) (L : V.Flag → V.Flag) where
  act : f.Tang → f.Tang
  seen {X x} : x.Seen X.unitPt → (act x).Seen (L X).unitPt
  mono : Monotone act
  trace (x y) : tr (act x) - tr (act y) = tr x - tr y

namespace Step
variable {f : Focus V.unitView} {L M : V.Flag → V.Flag}

def add {X : V.Flag} {r} (j : Jog X 0 r) : Step f (fun Y => Y+X) where
  act := f.push _ j.zero_ui
  seen h := by rw [HX.Obj.Flag.unitPt_add]; exact h.push _
  mono := (f.push_ok _).mono
  trace := by intros; rw [Focus.tr_push,Focus.tr_push,add_sub_add_right_eq_sub]

def thenDo (s : Step f L) (t : Step f M) : Step f (fun X => M (L X)) where
  act x := t.act (s.act x)
  seen h := t.seen (s.seen h)
  mono := t.mono.comp s.mono
  trace := by intros; rw [t.trace,s.trace]

lemma tr_seg (x y : f.Tang) : tr (seg x y (1/2)) = (tr x + tr y) / 2 := by
  apply (x.rep.seg y.rep (1/2)).tr.unique
  rw [cast_div,cast_one,cast_ofNat, Arena.Pt.tr_seg _ _ (by norm_num) (by norm_num)]
  refine ((x.rep.tr.add y.rep.tr).div (HasSt.ofNat 2) (by norm_num)).of_approx ?_
  trop +ring

def mid (s : Step f L) (t : Step f M) :
    Step f (fun X => (L X).seg (M X) (std (1/2:ℝ))) where
  act x := seg (s.act x) (t.act x) (1/2)
  seen h := by rw [unit_seg]; exact (s.seen h).seg (t.seen h) _
  mono _ _ h := seg_mono half (s.mono h) (t.mono h)
  trace x y := by rw [tr_seg,tr_seg]; linarith [s.trace x y,t.trace x y]


end Step

namespace Fit
variable (hp : Fit p z K)

/-- Lift a single tick. -/
lemma tick (r : d.Run) {W} (gw : p.Gate (nr r) W) {t h} (tn : 0 ≤ t) (hn : 0 < h) :
    ∃ T : Tick (rhythm q r) (hp.screen (nr r)) t h,
      ∀ X x, x.Seen X.unitPt → (T.step x).Seen (p.tick r W t h X).unitPt := by
  have lo := mul_nonneg (q.δ_pos d).le hn.le
  let kick (s : ℝ) : Step (hp.stage (nr r)) (p.kick (nr r) W s t h) :=
    (Step.add ((hp.shake_jog (nr r) s).scale₀ lo)).thenDo
      (Step.add (p.dip_jog (nr r) s t h)) |>.thenDo
      (Step.add (gw.jog.scale₀ lo)) |>.thenDo
      (Step.add (p.dip_jog (nr r) (-s) t h))
  let step : Step (hp.stage (nr r)) (p.tick r W t h) := (kick 1).mid (kick (-1))
  refine ⟨{
    kick := fun s => (kick s).act
    hit := ?_
    step := step.act
    average := fun _ => rfl
    mono := step.mono
    trace := step.trace
  }, fun _ _ => step.seen⟩
  intro s _ A k x read D sort
  have rn := (rhythm q r).ramp_nn tn
  obtain ⟨y,ry,sy⟩ := hp.sees_strand (nr r) k A rn
  rw [(hp.screen _).unique read ry]
  have hit := hp.kick_hit p.live_y gw k sort hn.le rn


  obtain ⟨w,rw',sw⟩ := hp.sees_strand (nr r) k (A.kick s t h D)
    ((rhythm q r).ramp_nn (add_nonneg tn hn.le))
  rw [Round.ramp_add] at sw
  rw [(((kick s).seen sy).eq sw).mpr hit.tiny]
  exact rw'

include hp

/-- Price-free drive. -/
lemma drive : p.Run K p.save where
  zero := hp.save_zero
  approx := hp.save_span
  approach r W gw reach start idle step e ep := by
    let R (t) (x : (hp.stage (nr r)).Tang) := ∃ X, reach t X ∧ x.Seen X.unitPt
    have M : Machine (rhythm q r) (hp.screen (nr r)) R := by
      constructor
      · obtain ⟨x,rx,sx⟩ := hp.opening r
        obtain ⟨X,ok,sp⟩ := start
        exact ⟨x,⟨X,ok,sx.of_tiny sp.tiny⟩,rx⟩
      · rintro t u _ le _ x ⟨X,ok,sx⟩
        exact ⟨X,idle t u le X ok,sx⟩
      · intro t h tn hn le
        obtain ⟨T,seen⟩ := hp.tick r gw tn hn
        refine ⟨T, ?_⟩
        rintro x ⟨X,ok,sx⟩
        exact ⟨_,step t h tn hn le X ok, seen X x sx⟩
    obtain ⟨y,ry,sy⟩ := hp.ending r
    obtain ⟨x,⟨X,ok,sx⟩,close⟩ := M.drive ry (e^2) (by positivity)
    refine ⟨X,ok,?_⟩
    have d := (Capped.st (sx.D sy)).mono close.le
    xrtrop +cash only [d,ep]

end Fit


/-- Sticky performance theorem. -/
theorem performance : Theorem :=
  of_run (fun hp => ⟨_,hp.drive⟩)

end OAI.NumberTheory.RankCircuits.Ballet
