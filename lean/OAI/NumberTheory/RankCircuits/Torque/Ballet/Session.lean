/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Keys
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Budget
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Threshold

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


/-- Data of a round with refs for main and storage. -/
structure Session (p : Play d q ε V) (a : w.Bundle V V') (m K : ℝ) (z : G.R)
    (S : ℕ → V.Flag) (r : d.Run) where
  main : V.Flag
  mem : V.Flag
  main_fits : main.Fits t.h
  mem_fits : mem.Fits t.h
  main_in : Span main (p.center (some r)) 0
  mem_in : Span mem (p.store S r.val) 0
  laws : Laws p a m K z
  run : p.Run K S

namespace Session

variable {S : ℕ → V.Flag} {r : d.Run}
variable (s : Session p a m K z S r)

def origin := s.main.prod s.mem

def target (_s : Session p a m K z S r) :=
  (p.ante (some r)).prod (p.compare (nr r))

def price (X) := cost (a ×ᵥ a) ε m X s.target

structure Reach (x : ℝ) (X : (V ×ₕ V).Flag) : Prop where
  move : Jog X s.origin (radius d q x)
  cap : Capped (s.price X - s.price s.origin) (toll d q m K x)

lemma fits : s.origin.Fits t.h := s.main_fits.prod s.mem_fits

lemma close :
    Span s.mem ((p.M 0).move (p.Y (std (φ d r.val)))) (20*room d q K) :=
  s.mem_in.touch ((s.run.approx _ r.isLt.le).move _)


lemma ori : Span s.origin (p.spot r p.y) (24*room d q K) := by
  have R := room_bounds d q s.laws.fit.one
  refine s.laws.fit.wide.span ?_ ?_
  · exact (s.main_in.touch (s.laws.fit.pin_main p.live_y r)).mono (by linarith [R.1])
  · exact (s.close.trans (s.laws.fit.pin_store p.live_y r (Or.inl rfl))).mono (by linarith)

lemma tgt : Span s.target (p.spot r p.x) (4*room d q K) :=
  s.laws.fit.wide.span (s.laws.fit.pin_main p.live_x r)
    (s.laws.fit.pin_store p.live_x r (Or.inr rfl))

lemma idle (x y) (le : x ≤ y) X (re : s.Reach x X) : s.Reach y X :=
  ⟨re.move.mono (radius_mono d q le),re.cap.mono (toll_mono d q s.laws.mp s.laws.fit.one le)⟩

variable [C.Compact] [w.Graded]

lemma charge {X Y W : (V ×ₕ V).Flag} (wk : Working p a K r W)
    (Xj : Jog X s.origin (50*room d q K))
    (Yj : Jog Y s.target (50*room d q K)) {u : ℝ}
    (lo : 0 ≤ u) (hi : u ≤ 2*room d q K) :
    Capped (cost (a ×ᵥ a) ε m (X+W.scale (std u)) Y - cost (a ×ᵥ a) ε m X Y)
      (u * rate d q m K) :=
  let pos := (room_bounds d q s.laws.fit.one).1
  Key.step wk s.laws.floor.pair s.laws.mp.le (Xj.fits s.fits)
    ((Xj.span.trans s.ori).mono (by linarith)) ((Yj.span.trans s.tgt).mono (by linarith)) lo (by linarith)


lemma start : ∃ X, s.Reach 0 X ∧ Span X (p.opening S r) 0 := by
  let u := Prism.rampAmt d q r.val
  have lo : 0 ≤ u := Prism.rampAmt_nn ..
  have hi : u ≤ 2*(q.δ d * q.C) :=
    (Prism.rampAmt_le d q r.isLt.le).trans (by rw [mul_left_comm]; exact le_rfl)
  have rb := room_bounds d q s.laws.fit.one
  refine ⟨s.origin + (p.prime r).scale (std u), ⟨?_,?_⟩, ?_⟩
  · exact (((s.laws.fit.prime_jog r).scale₀ lo).install _).mono
      (by unfold radius; linarith)
  · have nn : 0 ≤ 50*room d q K := by linarith [rb.1]
    refine (s.charge (s.laws.prime r) ((Jog.refl _).mono nn)
      ((Jog.refl _).mono nn) lo (by linarith [rb.2.2.1])).mono ?_
    unfold toll
    gcongr
    · exact (rate_pos _ _ s.laws.mp s.laws.fit.one).le
    · linarith
  · rw [Play.preload]
    exact (s.laws.fit.wide.span s.main_in s.mem_in).add_right _

lemma half {x X Y} (hx : s.Reach x X) (hy : s.Reach x Y) :
    s.Reach x (X.seg Y (std (1/2:ℝ))) := by
  refine ⟨hx.move.half hy.move, ?_⟩
  have c := s.laws.floor.pair.cost_mid (a ×ᵥ a) s.laws.mp.le
    (hx.move.fits s.fits) (hy.move.fits s.fits) s.target
  rw [← price, ← price, ← price] at c
  trop only [hx.cap,hy.cap,c]


/-- Charge for dipped gate, including forward and reverse dips. -/
lemma dip_charge {X W : (V ×ₕ V).Flag} (wk : Working p a K r W)
    (Xj : Jog X s.origin (7*room d q K)) (b x h)
    (dip : Jog (p.dip (nr r) b x h) 0 (2*room d q K))
    {u} (lo : 0 ≤ u) (hi : u ≤ 2*room d q K) :
    Capped (s.price (X + p.dip (nr r) b x h + W.scale (std u) +
      p.dip (nr r) (-b) x h) - s.price X) (u * rate d q m K) := by
  have pos := (room_bounds d q s.laws.fit.one).1
  have j := (dip.install X).trans Xj
  have c₁ := s.laws.floor.pair.cost_drag (a ×ᵥ a) s.laws.mp.le
    (Xj.fits s.fits) (dip.fits HX.Obj.Flag.fits_zero) s.target
  have c₂ := s.charge wk (j.mono (by linarith))
    ((dip.install s.target).mono (by linarith)) lo hi
  have j' := (((Key.jog wk).scale₀ lo).install _).trans j
  have c₃ := s.laws.floor.pair.cost_drag (a ×ᵥ a) s.laws.mp.le
    (j'.fits s.fits) ((p.dip_jog (nr r) (-b) x h).fits HX.Obj.Flag.fits_zero)
    (s.target + p.dip (nr r) b x h)
  rw [show s.target + _ + _ = s.target from p.dip_cancel ..] at c₃
  unfold price
  trop only [c₁,c₂,c₃,s.laws.dip_cancel r b x h]


lemma kick {X W} (wk : Working p a K r W) {x h : ℝ}
    (xn : 0 ≤ x) (hn : 0 < h) (le : x+h ≤ q.C)
    (re : s.Reach x X) (b : ℝ) (hb : IsSign b) :
    s.Reach (x+h) (p.kick (nr r) W b x h X) := by
  obtain ⟨pos,-,bd,-⟩ := room_bounds d q s.laws.fit.one
  have rx : radius d q x ≤ 6*room d q K := by
    refine (radius_mono d q (show x ≤ q.C by linarith)).trans ?_
    unfold radius
    linarith
  have lo := mul_nonneg (q.δ_pos d).le hn.le
  have u : q.δ d * h ≤ room d q K := by cash [q.δ_pos d]
  have hi : q.δ d * h ≤ 2*room d q K := by linarith
  have j := (((s.laws.fit.shake_jog (nr r) b).scale₀ lo).install X).trans re.move
  rw [hb.abs,mul_one] at j
  constructor
  · have d₁ := j.add_right (p.dip (nr r) b x h)
    have d₂ := ((((Key.jog wk).scale₀ lo).install _).trans d₁).add_right
      (p.dip (nr r) (-b) x h)
    rw [show s.origin + _ + _ = s.origin from p.dip_cancel ..] at d₂
    exact d₂.mono (by unfold radius; apply le_of_eq; ring)

  · have c₁ := s.charge (s.laws.shake r b hb)
      (re.move.mono (by linarith)) ((Jog.refl _).mono (by linarith)) lo hi
    rw [← price, ← price] at c₁
    have c₂ := s.dip_charge wk (j.mono (by linarith)) b x h
      ((p.dip_small _ hb xn hn.le le).mono (by linarith)) lo hi
    have c := (c₂.add c₁).add re.cap
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at c
    exact c.mono (by unfold toll; apply le_of_eq; ring)

lemma paid : ∃ Y, s.Reach q.C Y ∧ Span Y (p.ending S r) 0 := by
  obtain ⟨W,gw,wk⟩ := s.laws.gate r
  have approach := s.run.approach r W gw s.Reach s.start s.idle
    (fun _ _ x h le _ re => s.half (s.kick wk x h le re _ (Or.inl rfl))
      (s.kick wk x h le re _ (Or.inr rfl)))
  obtain ⟨Y,j,e,c⟩ := Recovery.close (a:=a ×ᵥ a) (ε:=ε) (m:=m)
    (X:=s.origin) (U:=s.target) (base:=s.price s.origin)
    (P:=p.ending S r) (bound:=toll d q m K q.C) (r:=radius d q q.C)
    (fun i pos =>
      let ⟨Y,re,ep⟩ := approach i pos
      ⟨Y,re.move,ep,re.cap⟩)
  exact ⟨Y,⟨j,c⟩,.of_tiny e⟩


lemma paid_grade {Y} (re : s.Reach q.C Y) :
    Capped
      ((cost a ε m Y.left (p.ante (some r)) - cost a ε m s.main (p.ante (some r))) +
       (cost a ε m Y.right (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val)))
      (bill d q m K) := by
  have switch : Capped
      (cost a ε m s.mem (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val))
      ((m/2) * (41*room d q K * (K*q.δ d))) := by
    rw [cost,cost,add_sub_add_left_eq_sub,← mul_sub]
    exact (s.laws.fit.compare_switch r s.close).scale (by linarith [s.laws.mp])
  have c := s.laws.floor.cost_grade a s.laws.mp.le (re.move.fits s.fits)
    (p.ante (some r)) (p.compare (nr r))
  have o := s.laws.floor.cost_prod (m:=m) a s.main_fits s.mem_fits
    (p.ante (some r)) (p.compare (nr r))
  have e := re.cap
  unfold price target origin at e
  refine ((e.add e).mono (by rw [two_mul]) |>.add switch).down ?_
  trop only [c,o]


/-- Run session, grade into separate output flags, pay. -/
theorem settle :
    ∃ F U : V.Flag, Jog F s.main (radius d q q.C) ∧ Jog U s.mem (radius d q q.C) ∧
      Span F (p.goal r) 0 ∧ Span U (p.store S (nr r)) 0 ∧
      Capped
        ((cost a ε m F (p.ante (some r)) - cost a ε m s.main (p.ante (some r))) +
         (cost a ε m U (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val)))
        (bill d q m K) := by
  obtain ⟨Y,re,span⟩ := s.paid
  unfold Play.ending at span
  have h := s.laws.fit.wide.seat_bound (p.goal r) (p.store S (nr r)) Y
  refine ⟨_,_,?_,?_,?_,?_,s.paid_grade re⟩
  · rw [← show s.origin.left = s.main from HX.Obj.Flag.left_prod ..]
    exact ⟨re.move.nn, ⟨fun u => (Hom.inl V V).preimage_mono (re.move.2.cut u),
      fun u => (Hom.inl V V).preimage_mono (re.move.2.back u)⟩⟩
  · rw [← show s.origin.right = s.mem from HX.Obj.Flag.right_prod ..]
    exact ⟨re.move.nn, ⟨fun u => (Hom.snd V V).image_mono (re.move.2.cut u),
      fun u => (Hom.snd V V).image_mono (re.move.2.back u)⟩⟩
  · trop only [span,h,EmbedStd.zero (K:=G.R)]
  · trop only [span,h,EmbedStd.zero (K:=G.R)]

end Session
