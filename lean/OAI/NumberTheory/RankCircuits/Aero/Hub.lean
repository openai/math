module

public import OAI.NumberTheory.RankCircuits.Aero.Raw
public import OAI.NumberTheory.RankCircuits.Aero.Quote

/-! # Routing to shifted hub -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


lemma hub_step (p : S.Site) :
    ∃ b : ℝ, ∀ r, Scene.Step (S.core r) (Scene.shift r p) b := by
  obtain ⟨a,x,rfl⟩ := Scene.exists_site p
  exact ⟨dist 0 x,fun r => by
    simpa only [a.site_shift,a.site_zero,dist_add_right,show Scene.shift r (0:S.Site) = S.core r by simp [Scene.shift,Scene.core]]
      using Scene.Step.apt a (0 + r • Scene.up ℝ) (x + r • Scene.up ℝ)⟩

namespace Inner

variable [Finite α] [Nonempty α] (d : Inner K L)

private def Fed (w : ℝ → (i : d.State S) → Ledger (d.market i) α) : Prop :=
  ∃ C, ∀ r, ∃ fee,
    (∀ p : d.Rep S, Tendsto fee p.f (𝓝 C)) ∧
    ∀ i, w r i ≤ stamp (d.market i) (S.core r) (@id α) + coin (fee i)

private lemma fed_stamp (s : S.Site) {B : Type} (f : α → B) :
    d.Fed (fun r i => stamp (d.market i) (Scene.shift r s) f) := by
  obtain ⟨b,h⟩ := hub_step s
  refine ⟨b * rangeLog f, fun r => ⟨_,fun p => (p.good.step (h r)).mul_const _, fun i => ?_⟩⟩
  rw [← d.dist_market]
  exact (stamp_move ..).trans (add_le_add (stamp_mono _ (fun _ _ => congrArg f)) le_rfl)


variable {x : Config S K α}

private lemma fed_shift (h : x.Good) :
    d.Fed (fun r i => d.raw i (shift r x)) := by
  induction x using Config.induction_on with
  | zero =>
    refine ⟨0,fun _ => ⟨_,fun _ => tendsto_const_nhds,fun i => ?_⟩⟩
    simp only [map_zero,add_zero]
    exact (stock_stamp ..).pos
  | add x y a b =>
    obtain ⟨cx,fx⟩ := a (good_add.mp h).1
    obtain ⟨cy,fy⟩ := b (good_add.mp h).2
    refine ⟨cx+cy,fun r => ?_⟩
    obtain ⟨f,tf,hf⟩ := fx r
    obtain ⟨g,tg,hg⟩ := fy r
    refine ⟨_,fun p => (tf p).add (tg p),fun i => ?_⟩
    beta_reduce
    rw [map_add,map_add]
    refine (add_le_add (hf i) (hg i)).trans ?_
    rw [add_add_add_comm,map_add]
    exact add_le_add (stock_stamp ..).clone le_rfl
  | record p f => simpa using d.fed_stamp p f
  | mask b f c s =>
    obtain ⟨C,g⟩ := d.fed_stamp (S.core (c+s)) f
    refine ⟨C,fun r => ?_⟩
    obtain ⟨fee,t,h'⟩ := g r
    refine ⟨fee,t,fun i => ?_⟩
    beta_reduce
    rw [shift_mask,raw_sensor]
    exact (d.lens_le i (good_mask.mp h)).trans
      (by simpa [Sensor.plus, add_right_comm c s r] using h' i)


lemma hub_cost (h : x.Good) :
    ∃ C, ∀ r, ∃ fee, (∀ p : d.Rep S, Tendsto fee p.f (𝓝 C)) ∧
      ∀ i, cost (d.raw i (shift r x)) ≤ (fee i : ℝ) := by
  obtain ⟨C,g⟩ := d.fed_shift h
  refine ⟨C,fun r => ?_⟩
  obtain ⟨fee,t,h'⟩ := g r
  refine ⟨fee,t,fun i => (cost_mono (h' i)).trans ?_⟩
  rw [cost_coin,cost_stamp,d.width i (by simp),i.price.width_singleton_na]
  simp

def spot (x : Config S K α) (i : d.State S) : ℝ := (cost (d.raw i x)).toReal

lemma spot_coe (hx : x.Valid) (i) : (d.spot x i : EReal) = cost (d.raw i x) := by
  obtain ⟨_,h⟩ := d.hub_cost hx.good
  obtain ⟨f,-,h⟩ := h 0
  simp only [shift_zero] at h
  exact EReal.coe_toReal ((h i).trans_lt (EReal.coe_lt_top _)).ne
    ((show (⊥ : EReal) < 0 by simp).trans_le (d.raw_cost_nn i hx)).ne'

lemma spot_nonneg (hx : x.Valid) (i) : 0 ≤ d.spot x i :=
  EReal.toReal_nonneg (d.raw_cost_nn i hx)


lemma stable_spot (hx : x.Valid) : Stable (d.spot x) := by
  obtain ⟨C,h⟩ := d.hub_cost hx.good
  obtain ⟨f,t,h⟩ := h 0
  simp only [shift_zero,← d.spot_coe hx,EReal.coe_le_coe_iff] at h
  apply stable_of_bounded
  intro p; refine ⟨0,C+1,?_⟩
  filter_upwards [(t p).eventually_le_const (show C < C+1 by simp)] with i hi
  exact ⟨d.spot_nonneg hx i,(h i).trans hi⟩

variable (m : Mean (d.Rep S))

/-- Inner costs. -/
def toll (x : Config S K α) := rate m (d.spot x)

lemma quote_spot (hx : x.Valid) : Quote m (d.spot x) (d.toll m x) :=
  (d.stable_spot hx).quote m

lemma toll_nonneg (hx : x.Valid) : 0 ≤ d.toll m x :=
  (quote_const m 0).le (d.quote_spot m hx) (d.spot_nonneg hx)

lemma toll_shift_le (hx : x.Valid) : ∃ C, ∀ r, d.toll m (shift r x) ≤ C := by
  obtain ⟨C,h⟩ := d.hub_cost hx.good
  refine ⟨C,fun r => ?_⟩
  obtain ⟨f,t,h⟩ := h r
  have hx' := (valid_shift r).mpr hx
  simp only [← d.spot_coe hx',EReal.coe_le_coe_iff] at h
  exact (d.quote_spot m hx').le (quote m t) h

lemma toll_pull [Finite β] [Nonempty β] (e : β ≃ α) (x : Config S K α) :
    d.toll m (pull e x) = d.toll m x := by unfold toll spot; simp


lemma toll_prod [Finite β] [Nonempty β] {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    d.toll m (x.prod y) = d.toll m x + d.toll m y := by
  apply (d.quote_spot m (hx.prod hy)).eq ((d.quote_spot m hx).add (d.quote_spot m hy))
  intro i
  rw [← EReal.coe_eq_coe_iff,EReal.coe_add,d.spot_coe (hx.prod hy),d.spot_coe hx,d.spot_coe hy,
    Config.prod,map_add,d.raw_pull,d.raw_pull,cost_prod]

variable {y : Config S K α}

lemma toll_mono (hx : x.Valid) (hy : y.Good) :
    d.toll m x ≤ d.toll m (x+y) := by
  apply (d.quote_spot m hx).le (d.quote_spot m (hx.add hy))
  intro
  rw [← EReal.coe_le_coe_iff,d.spot_coe hx,d.spot_coe (hx.add hy),map_add]
  exact cost_mono (le_add_of_nonneg_right (d.raw_nn _ hy))

omit [Nonempty α] in
lemma toll_congr (h : ∀ i, d.raw i x = d.raw i y) :
    d.toll m x = d.toll m y := by unfold toll spot; simp [h]

lemma toll_free {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    d.toll m (x + record p f) = d.toll m x :=
  d.toll_congr m (fun i => by simpa using (d.raw_hand i h).eq)

lemma toll_held {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) :
    d.toll m (x + sensor z) = d.toll m x :=
  d.toll_congr m (fun i => by simpa using (d.raw_held i hz h).eq)


lemma toll_le_pay (hx : x.Valid) (hy : y.Valid) {fee b} (hb : Quote m fee b)
    (h : ∀ i, d.raw i x ≤ d.raw i y + coin (fee i)) :
    d.toll m x ≤ d.toll m y + b := by
  apply (d.quote_spot m hx).le ((d.quote_spot m hy).add hb)
  intro
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,d.spot_coe hx,d.spot_coe hy,← cost_coin]
  exact cost_mono (h _)

lemma raw_move (i : d.State S) (x : Config S K α) {B : Type} (f : α → B) (p q : S.Site) :
    d.raw i (x + record q f) ≤ d.raw i (x + record p f) + coin (i.price.dist p q * rangeLog f) := by
  rw [map_add,map_add,raw_record,raw_record,add_assoc,← d.dist_market]
  exact add_le_add le_rfl (stamp_move ..)

lemma toll_move {B : Type} {f : α → B} {p q : S.Site} {r : ℝ}
    (h : Scene.Step p q r) (hx : (x + record p f).Valid) :
    d.toll m (x + record q f) ≤ d.toll m (x + record p f) + r * rangeLog f :=
  d.toll_le_pay m ((valid_move_record _).mp hx) hx ((step_quote m h).mul_const _)
    (fun i => d.raw_move i x f p q)
