/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Run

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


namespace Play

lemma live_y : p.Live p.y := Or.inl rfl
lemma live_x : p.Live p.x := Or.inr rfl

variable (p : Play d q ε V)

/-- Bin of an aligning center, marked. -/
def pin (r : d.Run) (c : Spin V) (i : Bin) :=
  (p.M (reg (nr r) i)).move (p.swivel c (nr r) (nr r) i)

/-- Aligning center for gate activation in the round. -/
def spot (r : d.Run) (c : Spin V) :=
  p.duet (nr r) (p.swivel c (nr r) (nr r))

lemma spot_prod (r c) : p.spot r c = (p.pin r c .main).prod (p.pin r c .store) := rfl

/-- Storage comparator after k rounds. -/
def compare (k : ℕ) := (p.M 0).move (p.X (std (φ d k)))

end Play

namespace Fit
variable (hp : Fit p z K)
include hp

lemma pos : 0 < K := lt_of_lt_of_le zero_lt_one hp.one

lemma line_st : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧
    ∀ {u v u₀ v₀}, HasSt u u₀ → HasSt v v₀ →
      HasSt ((p.Y u).nd (p.Y v)) (A * q.δ d * |u₀-v₀|) := by
  obtain ⟨A,lo,hi,h⟩ := hp.angle.line
  refine ⟨A, lo, hi, fun hu hv =>
    ((HasSt.ofReal G _).mul ?_).of_approx (h _ _ hu.bdd hv.bdd)⟩
  xrtrop only [(hu.sub hv).abs]


variable {c : Spin V} (live : p.Live c)
include live

lemma turn_span {u v u₀ v₀} (hu : HasSt u u₀) (hv : HasSt v v₀) :
    Span (p.turn c u) (p.turn c v) (K * q.δ d * |u₀-v₀|) := by
  rcases live with rfl|rfl
  · obtain ⟨A,-,hi,h⟩ := hp.line_st
    exact (Capped.st (h hu hv)).mono (by cash [q.δ_pos d])
  · refine (Capped.st ((HasSt.ofReal G _).mul ?_)).down
      (hp.angle.lipschitz _ _ hu.bdd hv.bdd)
    xrtrop only [(hu.sub hv).abs]

lemma spot_setting (r D) :
    p.Setting (nr r) (nr r) D (p.spot r c) := by
  refine ⟨c, blank, 0, live, blank_sorted D, le_rfl, ?_⟩
  rw [Play.setting_duet]
  exact p.duet_change _ fun i => (hp.blank_pose ..).symm

lemma spot_zero (r D) : (p.sorted (nr r) D).npair (p.spot r c) ≺ 1 := by
  let go (i) := hp.swivel_step live (-D.b i) (-D.m i) (2/d.N) (nr r) (nr r) i
  have m := go .main
  have s := go .store
  rw [show (-D.b Bin.store) = -(-D.b Bin.main) by rfl, cast_neg] at s
  rw [Play.sorted_duet,Play.spot,p.duet_pair _ _ _ hp.wide]
  rw [show (-D.b Bin.store) = -(-D.b Bin.main) by rfl]
  trop +ring only [m,s]


lemma pin_span (r i) {u u₀} (hu : HasSt u u₀)
    (h : ∀ l, |u₀ - σ d q l * (nr r - (riff (nr r) i + d.η * air d q l))| ≤ 4) :
    Span ((p.M (reg (nr r) i)).move (p.turn c u)) (p.pin r c i)
      (4*room d q K) := by
  apply Span.move
  refine (hp.turn live hu.bdd).span (hp.swivel live _ _ _) fun l =>
    ((hp.turn_span live hu (timing_st d q (nr r) (nr r) i l)).mono ?_).cap
  cash only [h l, room_bounds d q hp.one, q.δ_pos d,hp.pos]

lemma pin_main (r : d.Run) :
    Span ((p.M (nr r)).move c.base) (p.pin r c .main)
      (4*room d q K) := by
  rw [← hp.turn_zero live]
  apply hp.pin_span live r .main HasSt.zero
  intro l; rw [riff]
  cash [air_abs d q l,d.jitter,d.small,(σ_sign d q l).abs]

lemma pin_store (r : d.Run) {k} (hk : k = r.val ∨ k = nr r) :
    Span ((p.M 0).move (p.turn c (std (φ d k)))) (p.pin r c .store)
      (4*room d q K) := by
  apply hp.pin_span live r .store (HasSt.of_std _)
  intro l; rw [riff,φ]
  have gap : (k:ℝ)+1 = nr r ∨ (k:ℝ) = nr r := by rcases hk with rfl|rfl <;> simp [nr]

  split
  · next h => rw [σ_rank d q h]; cash [d.jitter,d.small,air_abs d q l]
  · next h =>
      have e : nr r = 1 := by
        unfold nr
        have t := d.test (Bool.eq_false_iff.mpr h)
        have := r.isLt
        omega
      rw [e]; push_cast; cash [d.jitter,d.small,air_abs d q l,(σ_sign d q l).abs]

omit live

lemma centered {r W} (gw : p.Gate (nr r) W) :
    W.npair (p.spot r p.y) =ₐ[2] W.npair (p.spot r p.x) := by
  let D : Dir := ⟨1, fun _ => 1, Or.inl rfl, fun _ => Or.inl rfl⟩
  trop only [hp.spot_zero p.live_y r D,hp.spot_zero p.live_x r D,
    gw.match_pair _ D _ _ (hp.spot_setting p.live_y r D) (hp.spot_setting p.live_x r D)]

lemma compare_zero : p.compare 0 = p.ante none := by
  change (p.M 0).move (p.turn p.x _) = (p.M 0).move p.x.base
  simp [φ,hp.turn_zero p.live_x]

lemma compare_final : p.compare d.N = p.post none := by
  rw [Play.compare,Play.post,φ]
  split
  · have e : tempo d ε * std (d.N:ℝ) = ε :=
      div_mul_cancel₀ _ (by xrtrop +cash [d.casts])
    rw [Play.X,e]
  · simp only [std_zero]
    exact congrArg _ (hp.turn_zero p.live_x)

lemma compare_span (r : d.Run) : Span (p.compare r.val) (p.compare (nr r)) (K*q.δ d) := by
  refine ((hp.turn_span p.live_x (HasSt.of_std _) (HasSt.of_std _)).move _).mono ?_
  unfold φ nr
  split <;> push_cast <;> cash [q.δ_pos d,hp.pos]


/-- Storage switch transported to the actual reference. -/
lemma compare_switch (r : d.Run) {F}
    (close : Span F ((p.M 0).move (p.Y (std (φ d r.val)))) (20*room d q K)) :
    Capped (F.nd (p.compare (nr r)) ^ 2 - F.nd (p.compare r.val) ^ 2)
      (41*room d q K * (K*q.δ d)) := by
  have c : Capped
      (((p.M 0).move (p.Y (std (φ d r.val)))).nd (p.compare (nr r)) ^ 2 -
        ((p.M 0).move (p.Y (std (φ d r.val)))).nd (p.compare r.val) ^ 2)
      (K*q.δ d ^ 2) := by
    rw [Play.compare,Play.compare,move_nd,move_nd,φ,φ]
    split
    · rw [show std (r.val:ℝ) = r.val by standardize; norm_num,
        show std (nr r:ℝ) = (r.val : ℝˢ)+1 by unfold nr; standardize; norm_num]
      exact hp.angle.switch _ r.isLt
    · rw [sub_self]; exact Capped.zero.mono (by cash [hp.pos])
  have h := (close.square (hp.compare_span r)).add c
  rw [sub_add_cancel] at h
  refine h.mono ?_
  have kp : 0 ≤ K*q.δ d := by cash [hp.pos,q.δ_pos d]
  have room : q.δ d ≤ room d q K := by cash [room_bounds d q hp.one,hp.one,q.δ_pos d]
  linear_combination mul_le_mul_of_nonneg_left room kp

end Fit
