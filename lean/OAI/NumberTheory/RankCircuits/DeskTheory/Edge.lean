module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Ready

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r : ℝ}

lemma Rail.suffix (h : Rail x M r) {T : Config S K α} (hT : T.Good) :
    Rail (x.attach T)
      (fun a => (M a).install (fun t => Shot.scale t (x.tariff T))) r where
  zero := by rw [h.zero]; rfl
  onto := h.onto
  pulse a := (h.roll a).install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht =>
      (h.price a _ (hT.scale ht)).trans (h.stock.scale hT ht))
  ported a := (h.ported a).install _
  joined a b := (h.joined a b).install fun _ _ hs ht => Shot.Adv.along _ hs ht
  scaled hp a := (h.scaled hp a).install fun _ ht => (Shot.scale_scale hp ht).symm
  q a s := by
    rw [install_shot,attach_shot,Shot.q_add,Shot.q_add,Shot.q_pull,Shot.q_pull,h.q,add_right_comm]

lemma Rail.rebase (h : Rail x M r) {f : α → β} (hf : Function.Surjective f)
    (d : ℝ → Clock → ℝ) (hl : ∀ a, Light (d a))
    (hp : ∀ a, ((M a).rebase f (d a)).Ported)
    (ha : ∀ a b s t, d (a+b) (s+t) = d a s + d b t)
    (hh : ∀ p a s, d (p*a) (p • s) = p * d a s) :
    Rail (x.rebase f (d 0)) (fun a => (M a).rebase f (d a)) r where
  zero := by rw [h.zero]
  onto := hf.comp h.onto
  pulse a := (h.pulse a).rebase _ (hl a)
  ported := hp
  joined a b := (h.joined a b).rebase _ (ha a b)
  scaled ht a := (h.scaled ht a).rebase _ (hh _ _)
  q := h.q

/-- Residual reel: attach a record in the far positive direction. -/
def residual (x : Reel C Ω α) (f : α → β) :=
  x.attach (send 1 f)

lemma Stock.residual (hx : x.Stock) (f : α → β) :
    (x.residual f).Stock :=
  hx.attach good_send

@[simp] lemma residual_port {f : α → β} :
    (x.residual f).port = x.port := rfl

lemma residual_cfg (f : α → β) {s : Clock} (hs : 0 ≤ s.now) :
    ((x.residual f).shot s).cfg =
      (x.shot s.rest).cfg + send s.now (f ∘ x.port) := by
  rw [residual,attach_cfg,scale_send hs,mul_one,pull_send]

section Line

private def script (x : Reel C Ω α) (f : α → β) (b t : ℝ) : Shot C α :=
  ⟨shift b (scale t (send 1 f)), (t+b)*x.H f⟩

variable (f : α → β)

private lemma script_cfg (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (script x f b t).cfg = send (t+b) f := by
  rw [script]
  dsimp
  rw [scale_send ht,mul_one,shift_send]

private lemma script_zero (t : ℝ) :
    script x f 0 t = Shot.scale t (x.tariff (send 1 f)) := by
  ext1
  · exact shift_zero
  · exact congrArg (· * x.H f) (add_zero t)

private lemma Rail.edge (h : Rail x M r) (k : ℝ) :
    Rail (x.residual f)
      (fun a => (M a).install (script x f (k*a))) (r + k*x.H f) := by
  refine ⟨?_,h.onto,?_,fun a => (h.ported a).install _,?_,?_,?_⟩
  · rw [h.zero,mul_zero,funext (script_zero (x := x) f)]
    rfl
  · intro a
    apply (h.roll a).install_pulse
    · intro t ht
      rw [script_cfg _ _ ht]
      exact good_send
    · filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(k*a))] with t ht ht'
      rw [script_cfg _ _ ht,h.price _ _ good_send]
      exact h.stock.send_price _ (neg_le_iff_add_nonneg.mp ht')
  · intro a b
    rw [mul_add]
    refine (h.joined a b).install fun s t hs ht => ?_
    exact ⟨(Push.along _ hs ht).shift _ _, by simp only [script]; ring⟩
  · intro p hp a
    refine (h.scaled hp a).install fun t ht => ?_
    ext1
    · simp only [script,Shot.cfg_scale]
      rw [mul_left_comm k p,scale_shift,scale_scale hp ht]
    · simp only [script,Shot.q_scale]; ring
  · intro a s
    simp only [install_shot,script,Shot.q_add,Shot.q_pull,h.q,residual,attach_q,H]
    ring

lemma Ready.residual_result (hx : x.Ready) :
    (x.residual f).Ready ∧ (x.residual f).e = x.e - x.H f := by
  obtain ⟨L,h⟩ := hx.mobile
  have b : (x.residual f).Behind := by
    unfold residual attach
    apply hx.behind.install
  have rail := h.toRail.edge f (-1)
  have m : Mobile (x.residual f)
      (fun a => (L a).install (script x f ((-1)*a))) (x.e - x.H f) := by
    refine ⟨by simpa only [sub_eq_add_neg,neg_one_mul] using rail,?_⟩
    intro a ha
    filter_upwards [rest_tendsto.eventually (h.slide ha)] with s hs
    rw [install_shot,Shot.cfg_add,Shot.cfg_pull,residual_port,
      residual,attach_cfg,h.port,map_add,add_right_comm _ _ (send _ _)]
    rw [← pull_shift, neg_one_mul]
    exact hs.add_right _
  exact ⟨m.ready b,m.entropy⟩

end Line

/-- Extend by a suffix at the old port, then fly to the far end of the
edge (rebasing the coordinate system). -/
def flight (x : Reel C Ω α) (f : α → β) (T : Config S K α) :=
  ((x.residual f).attach T).rebase f (fun s => -s.rest.now)

variable {T : Config S K α} {f : α → β}

@[simp] lemma flight_port : (x.flight f T).port = f ∘ x.port := rfl

lemma flight_shot (s : Clock) :
    (x.flight f T).shot s =
      Shot.shift (-s.rest.now) (((x.residual f).attach T).shot s) := rfl

lemma flight_cfg {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((x.flight f T).shot s).cfg =
      shift (-s.rest.now)
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  rw [flight_shot,Shot.cfg_shift,attach_cfg,residual_cfg f hs,residual_port,
    add_right_comm,map_add,shift_send,add_neg_cancel]

lemma Stock.flight_behind (hx : x.Stock) (f : α → β) (T : Config S K α) :
    (x.flight f T).Behind := by
  apply behind_of_full
  intro a
  filter_upwards [rest_tendsto.eventually (eventually_ge (cons (-a) 0))] with s hs
  rw [Clock.le_iff,now_cons,rest_cons] at hs
  refine ⟨-s.rest.now,by linarith only [hs.1],?_⟩
  rw [flight_port,flight_shot,Shot.cfg_shift,attach_cfg,Reel.residual,attach_cfg]
  have k := (hx.ported hs.2).comp f
  rw [show S.core (-s.rest.now) = Scene.shift (-s.rest.now) 0 by
    rw [← Scene.core_zero,Scene.shift_core,zero_add]]
  exact k.add.add.shift _

section

private def extending (x : Reel C Ω α) (f : α → β) (T : Config S K α)
    (a : ℝ) : Reel C Ω α :=
  (x.install (script x f a)).install
    (fun t => Shot.scale t ((x.residual f).tariff T))

private def rear (a : ℝ) (s : Clock) := -(s.rest.now+a)

private def soaring (x : Reel C Ω α) (f : α → β) (T : Config S K α)
    (a : ℝ) : Reel C Ω β :=
  (extending x f T a).rebase f (rear a)

private lemma soaring_cfg (a : ℝ) {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((soaring x f T a).shot s).cfg =
      shift (-(s.rest.now+a))
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  simp only [soaring,rear,extending,rebase_shot,install_shot,install_port,
    Shot.cfg_shift,Shot.cfg_add,Shot.cfg_pull,Shot.cfg_scale,tariff]
  rw [script_cfg _ _ hs, pull_send, add_right_comm, map_add, shift_send, add_neg_cancel]

lemma Stock.flight_result (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready ∧ (x.flight f T).e = x.H f := by
  have line : Rail ((x.residual f).attach T) (extending x f T) (x.H f) := by
    unfold extending
    simpa only [one_mul,zero_add] using (hx.rail.edge f 1).suffix hT
  have ported (a : ℝ) : (soaring x f T a).Ported := by
    intro s hs
    rw [parts_nonneg,parts_nonneg (x := s.rest)] at hs
    rw [soaring_cfg _ hs.2.1]
    exact holds_record.add_left
  have rail : Rail (x.flight f T) (soaring x f T) (x.H f) := by
    rw [flight,← show rear 0 = (fun s => -s.rest.now) by ext; simp [rear]]
    exact line.rebase hf rear (fun a => .step fun _ => .step fun t => .const (-(t+a))) ported
      (by intros; simp only [rear,rest_add,now_add]; ring)
      (by intros; simp only [rear,rest_smul,now_smul]; ring)
  suffices m : Mobile (x.flight f T) (soaring x f T) (x.H f) from
    ⟨m.ready (hx.flight_behind f T),m.entropy⟩
  refine ⟨rail,?_⟩
  intro a ha
  filter_upwards [rest_tendsto.eventually (eventually_ge 0)] with s hs
  rw [parts_nonneg] at hs
  rw [soaring_cfg _ hs.1,flight_cfg hs.1,flight_port,map_add (shift (-a)),
    shift_shift, ← neg_add, shift_send, zero_add,
    add_right_comm _ (send (-a) _) (send 0 _)]
  apply RD.cert
  apply RD.between (a := -(s.rest.now+a)) (b := 0)
  · rw [show S.core (-(s.rest.now+a)) = Scene.shift (-(s.rest.now+a)) 0 by
      rw [← Scene.core_zero,Scene.shift_core,zero_add]]
    exact ((RD.holds ((hx.ported hs.2).comp f)).add.shift _).add
  · exact RD.record_self.add_left
  · exact neg_le_neg (le_add_of_nonneg_left hs.1)
  · exact neg_nonpos.mpr ha

end

lemma Stock.flight_base (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good)
    (v : Flavor K) :
    (x.flight f T).price v 0 = ((x.residual f).attach T).price v 0 := by
  unfold flight
  apply ((hx.residual f).attach hT).roll.rebase_base
  exact (hx.flight_result hf hT).1.roll

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
