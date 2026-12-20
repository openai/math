/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Sway
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Screen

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


open Velo Window

def rhythm (q : Strip) (r : d.Run) : Round where
  k := r.val
  c := q.C
  η := d.η
  N := d.N
  k_nn := Nat.cast_nonneg _
  c_pos := q.clip
  many := by exact_mod_cast (show r.val+1 ≤ d.N from r.isLt)
  jitter := by cash [d.jitter,d.small]

lemma rhythm_start (r : d.Run) (q : Strip) :
    Prism.rampAmt d q r.val = q.δ d * (rhythm q r).ramp 0 := by
  simp only [Prism.rampAmt,Prism.δ,Strip.δ,rhythm,Round.ramp]; ring

lemma rhythm_end (r : d.Run) (q : Strip) :
    Prism.rampAmt d q (nr r) = q.δ d * (rhythm q r).ramp q.C := by
  simp only [Prism.rampAmt,Prism.δ,Strip.δ,rhythm,Round.ramp,nr,Nat.cast_add,Nat.cast_one]; ring

/-- Storage target after k rounds. -/
def Play.save (p : Play d q ε V) (k : ℕ) :=
  p.sway k + p.P.scale (std (Prism.rampAmt d q k))

@[local simp] private lemma clip_zero_left (x : ℝ) : clip 0 x = 0 := by
  rw [clip_comm,clip_zero]

namespace Fit
variable (hp : Fit p z K)


private lemma bins (j : ℕ) {a f X Y}
    (x : hp.Labelled j a f .main X) (y : hp.Labelled j a f .store Y) :
    ∃ t, hp.Reads j a f t ∧
      t.Seen (((p.M j).move X).prod ((p.M 0).move Y)).unitPt := by
  let F : Bin → V.Flag | .main => X | .store => Y
  exact reads_of (F:=F) (fun i => by cases i; exact x; exact y)

lemma opening (r : d.Run) :
    ∃ t, hp.Reads (nr r) ((rhythm q r).ramp 0) ((rhythm q r).path 0) t ∧
      t.Seen (p.opening p.save r).unitPt := by
  have nn := (rhythm q r).ramp_nn le_rfl
  refine hp.bins _
    (hp.blank.label nn (rhythm_start r q) ?_)
    ((hp.script_sway r.val).label nn (rhythm_start r q) ?_)
  · intro l v
    simp only [content, Round.path_main, soft, clip_zero_left,
      rhythm, riff,nr,Nat.cast_add,Nat.cast_one]
    ring
  · intro l v
    simp only [content, Round.path_store, soft, clip_zero_left, rhythm, riff,add_zero,
      abs_of_nonneg (show 0 ≤ (r.val:ℝ) from Nat.cast_nonneg _)]
    ring


lemma ending (r : d.Run) :
    ∃ t, hp.Reads (nr r) ((rhythm q r).ramp q.C) ((rhythm q r).path q.C) t ∧
      t.Seen (p.ending p.save r).unitPt := by
  have nn := (rhythm q r).ramp_nn q.clip.le
  unfold Play.ending Play.goal
  rw [Play.vote_sway]
  refine hp.bins _
    ((hp.script_sway (-1)).label nn (rhythm_end r q) ?_)
    ((hp.script_sway (nr r)).label nn (rhythm_end r q) ?_)
  · intro l v
    simp only [content, Round.path_main, soft, rhythm, riff,nr,Nat.cast_add,
      Nat.cast_one,abs_neg,abs_one]
    ring_nf
  · intro l v
    rw [abs_of_nonneg (show 0 ≤ (nr r : ℝ) from Nat.cast_nonneg _)]
    simp only [content, Round.path_store, soft, rhythm, riff, nr, Nat.cast_add,Nat.cast_one]
    ring_nf

include hp

lemma save_zero : Span (p.save 0) p.y.base 0 := by
  rw [Play.save]
  simp [Prism.rampAmt]
  obtain ⟨_,sx,x⟩ := hp.script_sway 0
  refine sx.span (hp.base p.live_y) fun l => Capped.zero.down ?_
  have t := ((x l).congr (g:=fun _ => 0) (fun v => by simp)).seen.tiny hp.draw_zero.seen
  trop only [t]


omit hp in
lemma clip_error (d : Recipe) (q : Strip) (k : ℕ) (le : k ≤ d.N) (l) (v : ℝ) :
    |(k*clip q.C (σ d q l * v) - air d q l *
      clip (|(k:ℝ)| * q.C) (d.η * (σ d q l * v))) - φ d k * v| ≤
      d.N * max (|v|-q.C) 0 + 4*|v| := by
  rw [sub_right_comm]
  refine (abs_sub _ _).trans ?_
  have hv : |σ d q l * v| = |v| := by rw [abs_mul,(σ_sign d q l).abs,one_mul]
  have err : |air d q l * clip (|(k:ℝ)| * q.C) (d.η * (σ d q l * v))| ≤ |v| := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (air_abs d q l)).trans
      ((clip_le _ _).trans ?_)
    rw [abs_mul,hv]; cash [d.jitter,d.small]
  have kn : (k:ℝ) ≤ d.N := by exact_mod_cast le
  unfold φ
  split
  · next rank =>
      apply add_le_add
      · rw [σ_rank d q rank,one_mul,abs_sub_comm,← mul_sub, ← soft, abs_mul,
          abs_soft q.clip.le,abs_of_nonneg (Nat.cast_nonneg _)]
        gcongr
      · linarith [abs_nonneg v]
  · next test =>
      rw [zero_mul,sub_zero,abs_mul]
      have k1 : (k:ℝ) ≤ 1 := by simpa [d.test (Bool.eq_false_iff.mpr test)] using kn
      cash [clip_le q.C (σ d q l * v)]


lemma save_span (k : ℕ) (le : k ≤ d.N) :
    Span (p.save k) (p.Y (std (φ d k))) (20*room d q K) := by
  have core : Span (p.sway k) (p.Y (std (φ d k))) (10*room d q K) := by
    obtain ⟨_,sx,x⟩ := hp.script_sway k
    refine sx.span (hp.turn p.live_y (by trop)) fun l =>
      hp.lag (x l) (hp.draw_line (HasSt.of_std _)) (fun v => ?_)
    rw [mul_assoc (q.δ d) (φ d k), ← mul_sub,abs_mul,abs_of_pos (q.δ_pos d)]
    exact mul_le_mul_of_nonneg_left (clip_error d q k le _ _) (q.δ_pos d).le
  refine (((hp.jog_P.scale₀ (Prism.rampAmt_nn d q k)).install _).span.trans core).mono ?_
  obtain ⟨pos,-,bound,-⟩ := room_bounds d q hp.one
  have h := Prism.rampAmt_le d q le
  rw [show Prism.δ d q = q.δ d by rfl] at h
  linarith

end Fit
