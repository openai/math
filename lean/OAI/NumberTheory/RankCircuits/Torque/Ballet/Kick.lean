/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Signals
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Alignment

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



lemma Span.add_right {X Y : V.Flag} {r} (h : Span X Y r) (Z : V.Flag) :
    Span (X+Z) (Y+Z) r := h.cap.down (AlmostLE.of_le (nd_add X Y Z))

lemma Span.touch {X Y Z : V.Flag} {r} (h : Span X Y 0) (g : Span Y Z r) :
    Span X Z r := by simpa only [zero_add] using h.trans g

namespace Play
variable (p : Play d q ε V) (j : ℕ)

/-- Pair jitter gate. -/
def shake (s : ℝ) := p.duet j (fun _ => p.line 0 s)

/-- Bump, with sign for addition or removal decided by the branch. -/
def dip (s t h : ℝ) := p.duet j (fun i => V.const (std (q.δ d * bump s t h i)))

/-- Raw kick. Even though our flags describe a pair, we need not
preserve splitting or grade in the middle of the dynamics. In
particular, the negative bump here is **not** assumed categorically
to undo the positive one on nonsplit inputs. -/
def kick (W : (V ×ₕ V).Flag) (s t h : ℝ) (X : (V ×ₕ V).Flag) :=
  X + (p.shake j s).scale (std (q.δ d * h)) + p.dip j s t h +
    W.scale (std (q.δ d * h)) + p.dip j (-s) t h

lemma setting_duet (k c A a) : p.setting j k c A a = p.duet j (p.pose j k c A a) := rfl

lemma sorted_duet (D) :
    p.sorted j D = p.duet j (fun i => p.step (-D.b i) (-D.m i) (2/d.N)) := rfl

end Play

lemma bump_neg (s t h i) : bump (-s) t h i = -bump s t h i := by cases i <;> simp [bump]

namespace Fit
variable (hp : Fit p z K) {c : Spin V} (live : p.Live c)
include hp live
variable {j : ℕ} {h r : ℝ}



lemma pulse_hit (j k A r s t) (hn : 0 ≤ h) :
    Span (p.setting j k c A r + (p.shake j s).scale (std (q.δ d * h)) + p.dip j s t h)
         (p.setting j k c (A.pulse s t h) r) 0 := by
  rw [Play.setting_duet, Play.setting_duet, Play.shake, Play.dip,
    Play.duet_scale, Play.duet_add, Play.duet_add]
  refine p.duet_span j hp.wide (fun i =>
    (((hp.pose live _ _ _ _ _).add ((hp.line _ _).scale _)).add (hp.const _)).same
      (hp.pose live _ _ _ _ _) (fun l => ?_))
  flat (p.turn c (timing d q j k i l)).unitPt p.P.unitPt
  rw [max_eq_left (show 0 ≤ G.ofReal (q.δ d * h) by xrtrop +cash only [hn,q.δ_pos d])]
  simp only [mix,Card.pulse,cast_zero,cast_mul,cast_add]
  ring

lemma revert_hit (j k A r s t h) :
    Span (p.setting j k c A r + p.dip j (-s) t h)
         (p.setting j k c (A.revert s t h) r) 0 := by
  rw [Play.setting_duet, Play.setting_duet, Play.dip, Play.duet_add]
  refine p.duet_span j hp.wide (fun i =>
    ((hp.pose live _ _ _ _ _).add (hp.const _)).same
      (hp.pose live _ _ _ _ _) (fun l => ?_))
  flat (p.turn c (timing d q j k i l)).unitPt p.P.unitPt
  rw [bump_neg]
  simp only [mix,Card.revert,cast_sub,cast_mul,cast_neg]
  ring


lemma rank_aligned (j k A D) (hn : 0 ≤ h) (rn : 0 ≤ r) :
    Aligned (p.setting j k c A r)
      (p.setting j k c (A.rank D h) (r+2*h/d.N)) (q.δ d * h) (p.sorted j D) := by
  rw [Play.setting_duet, Play.setting_duet, Play.sorted_duet]
  have dp := q.δ_pos d
  refine Aligned.duet p hp.wide j (fun i =>
    Aligned.pack (hp.pose live _ _ _ _ _) (hp.pose live _ _ _ _ _) (hp.step _ _ _)
      (mul_nonneg dp.le hn) (fun l => ?_))
  flat (p.turn c (timing d q j k i l)).unitPt p.P.unitPt
  iterate 4 rw [max_eq_left (by xrtrop +cash only [dp,hn,rn,d.casts])]
  simp only [mix,Card.rank,cast_sub,cast_mul,cast_neg,cast_div,cast_add]
  ring

lemma rank_hit {W} (gw : p.Gate j W) (k) {A : Card} {D} (sort : A.Sorted D h)
    (hn : 0 ≤ h) (rn : 0 ≤ r) :
    Span (p.setting j k c A r + W.scale (std (q.δ d * h)))
      (p.setting j k c (A.rank D h) (r+2*h/d.N)) 0 := by
  refine ((hp.rank_aligned live j k A D hn rn).replace ?_ (gw.size D)).span
    (mul_nonneg (q.δ_pos d).le hn)
  exact gw.match_pair k D _ _
    ⟨_,_,_,live,sort.weaken hn,rn,rfl⟩
    ⟨_,_,_,live,sort.after hn,by positivity,rfl⟩


lemma kick_hit {W} (gw : p.Gate j W) (k) {A : Card} {D} {s t : ℝ}
    (sort : (A.pulse s t h).Sorted D h)
    (hn : 0 ≤ h) (rn : 0 ≤ r) :
    Span (p.kick j W s t h (p.setting j k c A r))
      (p.setting j k c (A.kick s t h D) (r+2*h/d.N)) 0 := by
  have x := hp.rank_hit live gw k sort hn rn
  have y := hp.pulse_hit live j k A r s t hn
  exact (((y.add_right _).touch x).add_right _).touch (hp.revert_hit live j k _ _ s t h)

end Fit
