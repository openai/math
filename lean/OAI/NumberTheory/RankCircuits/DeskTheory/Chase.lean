module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Behind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

abbrev send (d : ℝ) (f : α → β) : Config S K α := record (S.core d) f

omit [NumberField K] in
lemma good_send {d : ℝ} {f : α → β} : (send d f : Config S K α).Good := good_record

omit [NumberField K] in
lemma pull_send (g : Ω → α) (d : ℝ) (f : α → β) :
    pull g (send d f : Config S K α) = send d (f ∘ g) := pull_record _

omit [NumberField K] in
lemma pull_full (g : Ω → α) (d : ℝ) :
    pull g (send d id : Config S K α) = send d g := pull_send g d id

omit [NumberField K] in
lemma shift_send (t d : ℝ) (f : α → β) :
    shift t (send d f : Config S K α) = send (d+t) f := shift_record _

omit [NumberField K] in
lemma scale_send {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (f : α → β) :
    scale t (send d f : Config S K α) = send (t*d) f := by
  rw [send,scale_record,Scene.smul_core ht]

-- A tuple read is equivalent to reading components.
omit [NumberField K] in
lemma match_pair (d : ℝ) (f : Ω → α) (g : Ω → β) :
    Match (send d f + send d g : Config S K Ω) (send d (fun i => (f i,g i))) := by
  have u : RD (send d (fun i => (f i,g i)) : Config S K Ω) (S.core d)
      (fun i => (f i,g i)) := .record_self
  have h : RD _ _ f := u.comp Prod.fst
  have k : RD _ _ g := u.comp Prod.snd
  refine ((RD.record_self.add.pair RD.record_self.add_left).cert).trans ?_
  rw [add_comm (_+_) _, ← add_assoc]
  exact (h.cert_two k).symm

omit [NumberField K] in
lemma match_prod {A B : Type} (d : ℝ) (f : α → A) (g : β → B) :
    Match ((send d f : Config S K α).prod (send d g)) (send d (Prod.map f g)) := by
  rw [Config.prod,pull_send,pull_send]
  exact match_pair ..

namespace Reel

/-- The second reel is up to recovery the first reel with a test
(and fee adjusted by a scalar). -/
structure Chase (x y : Reel C Ω α) (T : Config S K α) (d : ℝ) : Prop where
  port : y.port = x.port
  recover : ∀ᶠ s in horizon, Match (y.shot s).cfg (x.trial T s).cfg
  fee : ∀ᶠ s in horizon, (y.shot s).q = (x.shot s).q + d

variable {x y : Reel C Ω α} {T : Config S K α} {d : ℝ}

lemma Chase.refl (x : Reel C Ω α) : Chase x x 0 0 :=
  ⟨rfl, Eventually.of_forall fun _ => by rw [trial_zero]; exact .refl _,
    Eventually.of_forall fun _ => (add_zero _).symm⟩

lemma Chase.change (h : Chase x y T d) {U : Config S K α} (m : Match T U) :
    Chase x y U d :=
  ⟨h.port,h.recover.mono (fun _ n => n.trans ((m.pull _).add_left _)),h.fee⟩

lemma Chase.recover_trial (h : Chase x y T d) (U : Config S K α) :
    ∀ᶠ s in horizon, Match (y.trial U s).cfg (x.trial (T+U) s).cfg :=
  h.recover.mono fun _ n => by
    rw [trial_cfg,trial_cfg,h.port,map_add,← add_assoc]
    exact n.add_right _

lemma Chase.placeAt (h : Chase x y T d) (t : ℝ) :
    Chase (x.placeAt t) (y.placeAt t) (shift t T) d := by
  refine ⟨h.port,?_,h.fee⟩
  filter_upwards [h.recover] with s n
  rw [placeAt_trial]
  exact n.shift t

lemma Chase.prod (h : Chase x y T d) {u v : Reel C Ω' β} {U d'} (k : Chase u v U d') :
    Chase (x.prod u) (y.prod v) (T.prod U) (d+d') := by
  refine ⟨congrArg₂ Prod.map h.port k.port,?_,?_⟩
  · filter_upwards [h.recover,k.recover] with s a b
    rw [prod_trial]
    exact a.prod b
  · filter_upwards [h.fee,k.fee] with s a b
    simp only [prod_shot,Shot.q_prod,a,b]; abel

lemma Iso.chase {u v : Reel C Ω' β} {e E} (i : x.Iso u e E) (j : y.Iso v e E)
    {U : Config S K β} (h : Chase u v U d) :
    Chase x y (pull e U) d := by
  refine ⟨j.port_eq i h.port,?_,?_⟩
  · filter_upwards [h.recover] with s m
    rw [j.shot,i.trial]
    exact m.pull E
  · filter_upwards [h.fee] with s m
    rw [i.shot,j.shot]
    exact m

variable [Finite Ω] [Nonempty Ω]

lemma Chase.price (h : Chase x y T d) (hx : x.Roll) (hy : y.Roll)
    (v : Flavor K) {U : Config S K α} (hT : T.Good) (hU : U.Good) :
    x.price v (T+U) = y.price v U + d := by
  apply tendsto_nhds_unique (hx.tendsto v (hT.add hU))
  refine ((hy.tendsto v hU).add_const d).congr' ?_
  filter_upwards [h.recover_trial U,h.fee,eventually_ge 0] with s m f hs
  unfold Shot.bill
  rw [m.cost C v (hy.trial_valid hU hs) (hx.trial_valid (hT.add hU) hs),trial_q,trial_q,f]
  abel

lemma Roll.price_match (hx : x.Roll) (v : Flavor K) {U : Config S K α}
    (hT : T.Good) (hU : U.Good) (m : Match T U) :
    x.price v T = x.price v U := by
  apply hx.eq_raw v hT hU
  filter_upwards [eventually_ge 0] with s hs
  exact ((m.pull x.port).add_left _).cost C v (hx.trial_valid hT hs) (hx.trial_valid hU hs)

/-- Cold unit transmission price. -/
def H (x : Reel C Ω α) (f : α → β) : ℝ :=
  x.price .cold (send 1 f)

abbrev e (x : Reel C Ω α) := x.H id

lemma Roll.H_nonneg (hx : x.Roll) (f : α → β) : 0 ≤ x.H f :=
  hx.nonneg good_send

lemma Stock.send_price (hx : x.Stock) (f : α → β) (hd : 0 ≤ d) :
    x.price .cold (send d f) = d * x.H f := by
  rw [H,← hx.scale good_send hd,scale_send hd,mul_one]

variable [Finite Ω'] [Nonempty Ω']

lemma Roll.H_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll)
    {A B : Type} (f : α → A) (g : β → B) :
    (x.prod y).H (Prod.map f g) = x.H f + y.H g := by
  rw [H,H,H,← hx.price_prod hy .cold good_send good_send]
  exact (hx.prod hy).price_match .cold good_send
    (by simp [Config.prod,send]) (match_prod ..).symm

lemma Roll.e_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll) :
    (x.prod y).e = x.e + y.e :=
  hx.H_prod hy id id

lemma Iso.H {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll)
    {A : Type} (f : β → A) :
    x.H (f ∘ e) = y.H f := by
  rw [Reel.H,← pull_send]
  exact i.price hy .cold good_send

end Reel

omit [NumberField K] in
lemma send_inj {f : α → β} (hf : Function.Injective f) (d : ℝ) :
    send d f = (send d id : Config S K α) :=
  record_congr _ fun _ _ => hf.eq_iff

lemma Reel.Iso.e [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : Reel C Ω α} {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll) :
    x.e = y.e := by
  rw [Reel.e, Reel.H, ← send_inj e.injective]
  exact i.H hy id

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
