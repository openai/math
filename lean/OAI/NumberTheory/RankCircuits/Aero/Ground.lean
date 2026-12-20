module

public import OAI.NumberTheory.RankCircuits.Aero.Float

/-! # Cluster transport -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S)
    [Finite α] [Nonempty α] {I : Type} [Fintype I] {σ : Arch K}
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → β} {s d e ε : ℝ}
    (c : Cert b z u σ d)

def root : Ledger (mk i) α :=
  stamp (mk i) 0 id

def ground (u : α → β) (d e s : ℝ) :=
  root i + marks i d e u + stamp (mk i) (S.core (-s)) id

def pad (u : α → β) (d s : ℝ) :=
  root i + stamp (mk i) (S.core d) u + stamp (mk i) (S.core (-s)) id

lemma pad_le : pad i u d s ≤ ground i u d e s :=
  add_le_add (add_le_add le_rfl (le_add_of_nonneg_right (stock_stamp ..).pos)) le_rfl


lemma ground_price (u : α → β) (hd : 0 < d) (he : 0 < e)
    (hs : e ≤ s) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Pay (ground i u d e s)
      (s * mass α + d * rangeLog u + 3*ε) (root i) := by
  have x : dist 0 d = d := by rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos hd]
  have y : dist 0 (-e) = e := by rw [Real.dist_eq,zero_sub,neg_neg,abs_of_pos he]
  have w : dist (-e) (-s) = s-e := by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr hs)]
  filter_upwards [transfer p u x hε, transfer p (@id α) y hε, transfer p (@id α) w hε]
    with i cue fore aft
  rw [Scene.core_zero] at cue fore
  have hand : Hand (root i (α:=α)) (root i) := (stock_stamp ..).hand
  refine ((aft.use (stock_stamp ..).hand.before.before).trans
    (((cue.over (stamp_mono _ (fun _ _ => congrArg u))).add fore).use (hand.add hand))).budget ?_
  rw [show rangeLog (@id α) = mass α by simp [mass,rangeLog]]
  linarith

lemma dominates (r : I → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ j, r j ≤ M := by
  obtain ⟨b,h⟩ := (Set.finite_range r).bddAbove
  exact ⟨max 1 b,lt_max_of_lt_left zero_lt_one,fun j => le_max_of_le_right (h ⟨j,rfl⟩)⟩


lemma setup (he : ∀ j, c.reach ≤ e * (b j).b)
    {r : I → ℝ} (hr : ∀ j, 0 ≤ r j) (hε : 0 < ε) :
    ∀ᶠ i in p.f, ∃ C : I → Socket α,
      Pay (∑ j, center i (C j) (r j)) (c.theta + ε + ε) (root i) ∧
      ∀ j, ∃ L R,
        Meld u (fun x => σ (z j x)) (C j) L R ∧
        wraps u (b j).a d (c.g j) (r j) i.t ε L ∧
        wraps id (b j).b e (c.h j) (r j) i.t ε R := by
  obtain ⟨M,hM,hm⟩ := dominates r
  filter_upwards [p.good.temp.eventually (c.factor _ _ hM hε),
    vent p _ (rows_limit hr) (@id α) hε] with i hi v
  obtain ⟨C,L,R,meld,box,left,right⟩ := hi
  have g (j) := mul_le_mul_of_nonneg_right (hm j) (pos i).le
  have a (j) (k : Seat (r j) i.t) := (seg_le (mul_nonneg (hr j) (pos i).le) k).trans (g j)
  refine ⟨C,?_,?_⟩
  · simp only [center,kiosk_sum]
    exact v.post _ _ (fun x y h => by rw [show x=y from h]) (fun _ _ => box _ _ _ (fun _ => a ..) (fun _ => a ..))
  · intro j
    refine ⟨_,_, meld j, fun x k l hl hk => left _ _ _ _ hl (hk.trans (g j)), ?_⟩
    intro x k l hl hk
    exact (right j x k l hl (hk.trans (g j))).trans (Real.exp_le_exp.mpr
      (add_le_add (mul_le_mul_of_nonneg_right (he j) (by exact sub_nonneg.mpr (by exact_mod_cast hl))) le_rfl))


def flight (σ : Arch K) (b : I → Band) (z : I → α → 𝓞 K) (u : α → β)
    (d s : ℝ) (r : I → ℝ) :=
  pad i u d s + ∑ j, load i σ (point (b j) (z j) s) (r j)

def ceiling (s : ℝ) := s * (mass α + ∑ j, (b j).rate) + d * rangeLog u + c.bound


omit [Nonempty α] in
lemma Pay.release {i : State S} {u v : Ledger (mk i) α} {c a b : ℝ}
    (h : Pay u c v) (g : cost v ≤ a) (le : a+c ≤ b) :
    cost u ≤ b :=
  (cost_mono h.le).trans (by
    rw [cost_coin]
    refine (add_le_add g le_rfl).trans ?_
    rwa [← EReal.coe_add,EReal.coe_le_coe_iff])

lemma transport (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ (p : Rep S) (r : I → ℝ), (∀ j, 0 ≤ r j) →
      ∀ᶠ i in p.f, cost (flight i σ b z u d s r) ≤ ↑(ceiling c s + ε) := by
  obtain ⟨e,he,dom⟩ := dominates fun j => c.reach / (b j).b
  have reach (j) := (div_le_iff₀ (b j).pos').mp (dom j)
  let δ := ε / (6 + 10 * Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun j =>
      dispatch (S:=S) σ (b j) (z j) u hd he (c.gauge_g j) (c.gauge_h j) hδ),
      eventually_ge_atTop e] with s hs se p r hr
  filter_upwards [eventually_all.mpr (fun j => hs j _ (hr j) p),
    setup p c reach hr hδ, ground_price p u hd he se hδ,
    hub (α:=α) p hδ] with i send fix price zero
  obtain ⟨C,ctr,R⟩ := fix
  choose L R meld left right using R
  have t := pay_sum (fun j => send j _ _ _ (meld j) (left j) (right j))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at t
  have g : Hand (ground i u d e s) (root i + ∑ _ : I, marks i d e u) :=
    (stock_stamp ..).hand.more.more.add (hand_sum fun _ _ =>
      ((stock_stamp ..).add (stock_stamp ..)).hand.before.more)
  refine ((((t.trans (ctr.after _)).use g).trans price).sub
    (add_le_add (pad_le i) le_rfl)).release zero ?_
  simp only [tariff, ceiling, Cert.bound, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_add_distrib, ←Finset.mul_sum]
  have eq : δ * (6 + 10*(Fintype.card I : ℝ)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linear_combination eq.le

omit [Finite α] [Nonempty α] in
lemma interior_cluster (hs : 0 < s) :
    Interior (cluster S b z s) := by
  refine ⟨valid_id.sep.add.add, ?_⟩
  simp [Strict, cluster, Multiset.mem_sum, Config.mask]
  intro
  exact hs


lemma ticket_cert [NumberField K] (m : Mean (Rep S)) (M : Mesh)
    (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ n, 0 < n →
      ticket m σ M n (cluster S b z s + record (S.core d) u) ≤ ceiling c s + ε := by
  filter_upwards [eventually_gt_atTop 0, transport (S:=S) c hd hε] with s hs h n hn
  have hx : (cluster S b z s + record (S.core d) u).Valid := (interior_cluster hs).record.valid
  refine (play_quote m (.arch σ 1 zero_lt_one) M hn hx).le' (quote_const ..) fun p => ?_
  let Z j := point (b j) (z j) s
  let r (o : I → Pick n) (j) := radius M (Z j) (o j)
  filter_upwards [eventually_all.mpr fun o => h p (r o) (fun _ => radius_nn ..)] with i hot
  apply peak_le hn hx.sep
  rw [cluster,add_right_comm _ (∑ _, _),add_right_comm _ (record (S.core (-s)) _)]
  simp only [map_add, map_sum, boxes_record,Config.mask,boxes_sensor,Set.singleton_add_singleton]
  rintro _ ⟨_,rfl,_,hm,rfl⟩
  obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetSum ..).mp hm
  choose o ho using fun j => hg (Finset.mem_univ j)
  calc
    _ ≤ cost (repeatBy (Fin n) (flight i σ b z u d s (r o))) := by
      apply cost_mono
      simp only [flight,pad,map_add,map_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      rw [← ho]
      exact packet_load i σ M hs.le hn _
    _ ≤ _ := by
      rw [cost_repeatBy,Fintype.card_fin,← nsmul_eq_mul, EReal.coe_nsmul]
      exact nsmul_le_nsmul_right (hot o) _
