module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Shot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- A clock-driven configuration together with a visible symbol
(the port alphabet). -/
@[ext]
structure Reel (C : Costs S K) (Ω α : Type) where
  shot : Clock → Shot C Ω
  port : Ω → α

namespace Reel

variable {x y : Reel C Ω α} {T : Config S K α} {s : Clock}

/-- Extend by a test with the same charge. -/
def trial (x : Reel C Ω α) (T : Config S K α) (s : Clock) : Shot C Ω :=
  ⟨(x.shot s).cfg + pull x.port T, (x.shot s).q⟩

@[simp] lemma trial_cfg : (x.trial T s).cfg = (x.shot s).cfg + pull x.port T := rfl
@[simp] lemma trial_q : (x.trial T s).q = (x.shot s).q := rfl
@[simp] lemma trial_zero : x.trial 0 s = x.shot s := by ext1 <;> simp

/-- Port readable at zero. -/
def Ported (x : Reel C Ω α) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → (x.shot s).cfg.Holds 0 x.port

/-- Compatibility of components in adding times. -/
structure Joined (x y z : Reel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  adv {s t : Clock} : 0 ≤ s → 0 ≤ t → (x.shot s).Adv (y.shot t) (z.shot (s+t))

def Hom (x : Reel C Ω α) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃s⦄, 0 ≤ s → x.shot (r • s) = Shot.scale r (x.shot s)

lemma Joined.trial {z : Reel C Ω α} (h : Joined x y z)
    {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {U V : Config S K α} (p : Push T U V) :
    (x.trial T s).Adv (y.trial U t) (z.trial V (s+t)) := by
  refine ⟨?_,(h.adv hs ht).q⟩
  rw [trial_cfg, trial_cfg, trial_cfg, h.left, h.right]
  exact (h.adv hs ht).push.add (p.pull _)

/-- Like `trial`, but testing a particular shot (e.g., quote). -/
def test (x : Reel C Ω α) (T : Config S K α) (u : Shot C Ω) : Shot C Ω :=
  ⟨u.cfg + pull x.port T,u.q⟩

@[simp] lemma test_zero (x : Reel C Ω α) (u : Shot C Ω) : x.test 0 u = u := by simp [test]

variable [Finite Ω] [Nonempty Ω]

/-- A reel capturing cold costs. -/
structure Pulse (x : Reel C Ω α) : Prop where
  light : Light x.shot
  valid {s : Clock} : 0 ≤ s → (x.shot s).cfg.Valid
  capture (a : Clock) :
    Tendsto (fun s => (x.shot (s-a)).bill .cold) horizon (𝓝 0)

/-- The second reel is accessible from the first by a capturing push. -/
def Reaches (x z : Reel C Ω α) : Prop :=
  ∃ y : Reel C Ω α, y.Pulse ∧ y.Ported ∧ Joined x y z

structure Roll (x : Reel C Ω α) : Prop extends Pulse x where
  reaches : x.Reaches x

/-- A stock is a conic ported roll. -/
structure Stock (x : Reel C Ω α) : Prop extends Pulse x where
  onto : Function.Surjective x.port
  ported : x.Ported
  joined : Joined x x x
  hom : Hom x

lemma Stock.roll (hx : x.Stock) : x.Roll :=
  ⟨hx.toPulse,x,hx.toPulse,hx.ported,hx.joined⟩

lemma Pulse.capture_zero (hx : x.Pulse) :
    Tendsto (fun s => (x.shot s).bill .cold) horizon (𝓝 0) := by
  simpa using hx.capture 0

lemma Pulse.trial_valid (hx : x.Pulse) (hT : T.Good) (hs : 0 ≤ s) :
    (x.trial T s).cfg.Valid :=
  (hx.valid hs).add ((good_pull _).mpr hT)

/-- A trial quote (possibly off the reel), e.g., out-of-sync components.
Later we'll see arbitrary independent evaluations on factor reels yield
such quotes for the product reel. -/
structure Quote (x : Reel C Ω α) (u : Shot C Ω) : Prop where
  valid : u.cfg.Valid
  complete_to (a : Clock) :
    ∃ d : Clock → Shot C Ω,
      Tendsto (fun t => (d t).bill .cold) horizon (𝓝 0) ∧
      ∀ᶠ t in horizon, (d t).cfg.Valid ∧ (d t).cfg.Holds 0 x.port ∧
        u.Adv (d t) (x.shot (t-a))

lemma Reaches.port (h : x.Reaches y) : x.port = y.port := h.choose_spec.2.2.left

lemma Reaches.quote (h : x.Reaches y) (hx : x.Pulse) (hs : 0 ≤ s) :
    y.Quote (x.shot s) := by
  obtain ⟨z,hz,hp,g⟩ := h
  refine ⟨hx.valid hs, fun a => ⟨fun t => z.shot (t-(a+s)), hz.capture _, ?_⟩⟩
  filter_upwards [eventually_ge (a+s)] with t ht
  rw [show t-a = s+(t-(a+s)) by abel, ← g.right]
  have k := sub_nonneg.mpr ht
  exact ⟨hz.valid k,hp k,g.adv hs k⟩

lemma Roll.quote (hx : x.Roll) (hs : 0 ≤ s) : x.Quote (x.shot s) :=
  hx.reaches.quote hx.toPulse hs

variable {u : Shot C Ω}

lemma Quote.eventually_lt (h : x.Quote u) (hT : T.Good) {v : Flavor K} {b : ℝ}
    (hb : (x.test T u).bill v < b) (a : Clock) :
    ∀ᶠ t in horizon, (x.trial T (t-a)).bill v < b := by
  obtain ⟨d,lim,ev⟩ := h.complete_to a
  filter_upwards [ev,lim.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with t ⟨hd,hh,g⟩ ht
  have j : (x.test T u).Adv (x.test (scale 0 T) (d t)) (x.trial T (t-a)) :=
    ⟨g.push.add ((Push.stationary T).pull _),g.q⟩
  refine (j.bill v
    (h.valid.add ((good_pull _).mpr hT))
    (hd.add ((good_pull _).mpr (good_collapse T)))).trans_lt ?_
  rw [show (x.test (scale 0 T) (d t)).bill .cold = (d t).bill .cold by
    exact congrArg (· - (d t).q) (cost_collapse C hd hh T)]
  exact lt_sub_iff_add_lt'.mp ht

lemma Quote.nonneg (h : x.Quote u) (hx : x.Pulse) : 0 ≤ u.bill .cold := by
  by_contra! hu
  obtain ⟨b,hb,b0⟩ := exists_between hu
  have e := h.eventually_lt good_zero (v := .cold) (b := b) (by simpa using hb) 0
  simp only [trial_zero, sub_zero] at e
  exact b0.not_ge (le_of_tendsto hx.capture_zero (e.mono fun _ g => g.le))

lemma Quote.fees (h : x.Quote u) {w : Shot C Ω} (k : x.Quote w) (f : Fees K) :
    f.total u.cfg = f.total w.cfg := by
  obtain ⟨_,_,a⟩ := h.complete_to 0
  obtain ⟨_,_,b⟩ := k.complete_to 0
  obtain ⟨_,⟨_,_,i⟩,_,_,j⟩ := (a.and b).exists
  exact (i.push.fees f).2.trans (j.push.fees f).2.symm

/-- Price after a test (already stripped of the charge).
This equals both a synchronized reel limit and an infimum searched
over a more generous class of quotes. -/
def price (x : Reel C Ω α) (v : Flavor K) (T : Config S K α) : ℝ :=
  ⨅ w : {w // x.Quote w}, (x.test T w.1).bill v

namespace Roll

variable (hx : x.Roll)
include hx

lemma price_quote (h : x.Quote u) (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ (x.test T u).bill v := by
  refine ciInf_le (f := fun w : {w // x.Quote w} => (x.test T w.1).bill v) ?_ ⟨u,h⟩
  refine ⟨-(Fintype.card (Arch K) * C.fees.total u.cfg), ?_⟩
  rintro _ ⟨⟨w,k⟩,rfl⟩
  rw [h.fees k]
  refine le_trans (b := w.bill v)
    (neg_le_iff_add_nonneg.mpr ((k.nonneg hx.toPulse).trans (Shot.lower v k.valid))) ?_
  exact sub_le_sub_right (C.mono _ k.valid ((good_pull _).mpr hT)) _

lemma price_le (v : Flavor K) (hT : T.Good) (hs : 0 ≤ s) :
    x.price v T ≤ (x.trial T s).bill v :=
  hx.price_quote (hx.quote hs) v hT

lemma tendsto_sub (v : Flavor K) (hT : T.Good) (a : Clock) :
    Tendsto (fun t => (x.trial T (t-a)).bill v) horizon (𝓝 (x.price v T)) := by
  refine tendsto_order.2 ⟨fun _ hb => ?_, fun b hb => ?_⟩
  · exact (eventually_ge a).mono fun _ ht => hb.trans_le (hx.price_le v hT (sub_nonneg.mpr ht))
  · have : Nonempty {w // x.Quote w} := ⟨⟨_,hx.quote le_rfl⟩⟩
    obtain ⟨⟨_,h⟩,k⟩ := exists_lt_of_ciInf_lt hb
    exact h.eventually_lt hT k a

lemma tendsto (v : Flavor K) (hT : T.Good) :
    Tendsto (fun t => (x.trial T t).bill v) horizon (𝓝 (x.price v T)) := by
  simpa using hx.tendsto_sub v hT 0

lemma tendsto_base (v : Flavor K) :
    Tendsto (fun t => (x.shot t).bill v) horizon (𝓝 (x.price v 0)) := by
  simpa using hx.tendsto v good_zero

lemma cold_zero : x.price .cold 0 = 0 :=
  tendsto_nhds_unique (hx.tendsto_base _) hx.capture_zero

lemma reaches_le (hy : y.Roll) (h : x.Reaches y) (v : Flavor K) (hT : T.Good) :
    y.price v T ≤ x.price v T := by
  apply ge_of_tendsto (hx.tendsto v hT)
  filter_upwards [eventually_ge 0] with t ht
  rw [trial,h.port]
  exact hy.price_quote (h.quote hx.toPulse ht) v hT

lemma compare_raw {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg ≤ C.cost v (x.trial U s).cfg) :
    x.price v T ≤ x.price v U :=
  le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hU)
    (h.mono fun _ g => sub_le_sub_right g _)

lemma eq_raw {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg = C.cost v (x.trial U s).cfg) :
    x.price v T = x.price v U :=
  le_antisymm
    (hx.compare_raw v hT hU (h.mono fun _ g => g.le))
    (hx.compare_raw v hU hT (h.mono fun _ g => g.ge))

lemma mono {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    x.price v T ≤ x.price v (T+U) := by
  apply hx.compare_raw v hT (hT.add hU)
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg (T := T+U),map_add,← add_assoc]
  exact C.mono _ (hx.trial_valid hT hs) ((good_pull _).mpr hU)

lemma base_le (v : Flavor K) (hT : T.Good) : x.price v 0 ≤ x.price v T := by
  simpa using hx.mono v good_zero hT

lemma nonneg (hT : T.Good) : 0 ≤ x.price .cold T :=
  hx.cold_zero ▸ hx.base_le .cold hT

lemma fin_le (v : FinPlace K) (hT : T.Good) :
    x.price (.fin v) T ≤ x.price .cold T := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hT)
  exact (eventually_ge 0).mono fun _ hs =>
    sub_le_sub_right (C.fin_le (hx.trial_valid hT hs) _) _

lemma fees_trial (T : Config S K α) (hs : 0 ≤ s) (f : Fees K) :
    f.total (x.trial T s).cfg = f.total (x.trial T 0).cfg := by
  rw [trial_cfg,trial_cfg, fees_add,fees_add, (hx.quote hs).fees (hx.quote le_rfl)]

lemma upper (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ x.price .cold T + C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact Shot.upper v (hx.trial_valid hT hs)

lemma lower (v : Flavor K) (hT : T.Good) :
    x.price .cold T ≤ x.price v T +
      Fintype.card (Arch K) * C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact Shot.lower v (hx.trial_valid hT hs)

lemma pf (hT : T.Good) (p : Finset (FinPlace K)) :
    ∑ v ∈ p, (x.price .cold T - x.price (.fin v) T) ≤
    ∑ σ, (x.price (.arch σ) T - x.price .cold T) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
  filter_upwards [eventually_ge 0] with s hs
  simp only [Shot.bill, sub_sub_sub_cancel_right]
  exact C.pf (hx.trial_valid hT hs) p

lemma collapse (hp : x.Ported) (hT : T.Good) (U : Config S K α) :
    x.price .cold (T + scale 0 U) = x.price .cold T := by
  apply hx.eq_raw _ (hT.add (good_collapse U)) hT
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg,map_add,← add_assoc]
  exact cost_collapse C (hx.trial_valid hT hs) (hp hs).add U

end Roll

omit [NumberField K] in
lemma _root_.OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Push.good {T U V : Config S K α}
    (p : Push T U V) (hT : T.Good) (hU : U.Good) : V.Good :=
  (p (1/2) ⟨by norm_num, by norm_num⟩).good ⟨by norm_num, by norm_num⟩
    (hT.scale (by norm_num)) (hU.scale (by norm_num))

lemma Joined.price_le {z : Reel C Ω α} (j : Joined x y z)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    (v : Flavor K) {U V : Config S K α} (hT : T.Good) (hU : U.Good)
    (p : Push T U V) :
    z.price v V ≤ x.price v T + y.price .cold U := by
  apply ge_of_tendsto ((hx.tendsto _ hT).add (hy.tendsto _ hU))
  filter_upwards [eventually_ge 0] with s hs
  exact (hz.price_le v (p.good hT hU) (add_nonneg hs hs)).trans
    ((j.trial hs hs p).bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs))

lemma Stock.price_push (hx : x.Stock) (v : Flavor K)
    {U V : Config S K α} (hT : T.Good) (hU : U.Good) (p : Push T U V) :
    x.price v V ≤ x.price v T + x.price .cold U :=
  hx.joined.price_le hx.roll hx.roll hx.roll v hT hU p

/-- Reel homogeneity generalized to a relation between two different reels. -/
structure Scaled (x y : Reel C Ω α) (r : ℝ) : Prop where
  port : y.port = x.port
  eq {s : Clock} : 0 ≤ s → y.shot (r • s) = Shot.scale r (x.shot s)

variable {r : ℝ}

omit [Finite Ω] [Nonempty Ω] in
lemma Hom.scaled (h : x.Hom) (hr : 0 ≤ r) : Scaled x x r := ⟨rfl, fun hs => h hr hs⟩

omit [Finite Ω] [Nonempty Ω] in
lemma Scaled.trial (h : Scaled x y r) (T : Config S K α) (hs : 0 ≤ s) :
    y.trial (scale r T) (r • s) = Shot.scale r (x.trial T s) := by
  ext1 <;> simp [h.port, h.eq hs, pull_scale]

lemma Scaled.cold (h : Scaled x y r) (hr : 0 ≤ r) (hx : x.Roll) (hy : y.Roll)
    (hT : T.Good) :
    y.price .cold (scale r T) = r * x.price .cold T := by
  apply le_antisymm
  · apply ge_of_tendsto ((hx.tendsto _ hT).const_mul r)
    filter_upwards [eventually_ge 0] with s hs
    rw [← Shot.scale_bill (hx.trial_valid hT hs) hr, ← h.trial T hs]
    exact hy.price_le _ (hT.scale hr) (smul_nonneg hr hs)
  rcases hr.eq_or_lt with rfl|hp
  · rw [zero_mul]; exact hy.nonneg (hT.scale hr)
  apply ge_of_tendsto (hy.tendsto _ (hT.scale hr))
  filter_upwards [eventually_ge 0] with s hs
  have ht := smul_nonneg (inv_pos.mpr hp).le hs
  refine (mul_le_mul_of_nonneg_left (hx.price_le _ hT ht) hr).trans_eq ?_
  rw [← Shot.scale_bill (hx.trial_valid hT ht) hr, ← h.trial T ht, smul_inv_smul₀ hp.ne']

lemma Scaled.fees (h : Scaled x y r) (T : Config S K α) (f : Fees K) :
    f.total (y.trial (scale r T) 0).cfg = f.total (x.trial T 0).cfg := by
  have t := h.trial T le_rfl
  rw [smul_zero] at t
  rw [t,Shot.cfg_scale,fees_scale]

lemma Stock.scale (hx : x.Stock) (hT : T.Good) (hr : 0 ≤ r) :
    x.price .cold (scale r T) = r * x.price .cold T :=
  (hx.hom.scaled hr).cold hr hx.roll hx.roll hT

lemma Stock.expansion (hx : x.Stock) (v : Flavor K)
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hT : T.Good) :
    x.price v (Config.scale t T) ≤
      x.price v (Config.scale r T) + (t-r) * x.price .cold T := by
  have hh := sub_nonneg.mpr ht
  simpa only [add_sub_cancel, hx.scale hT hh]
    using hx.price_push v (hT.scale hr) (hT.scale hh) (Push.along T hr hh)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
