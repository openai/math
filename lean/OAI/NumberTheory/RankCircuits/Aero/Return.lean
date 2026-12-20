module

public import OAI.NumberTheory.RankCircuits.Aero.Gate

/-! # Returning to inner costs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

lemma width_bounded (s : Finset S.Site) :
    ∃ W, ∀ p : d.Rep S, ∀ᶠ i in p.f, i.price.width s ≤ W := by
  choose r h using fun q : S.Site => step_zero q
  refine ⟨r 0 + ∑ q ∈ s, r q + 1,fun p => ?_⟩
  have a := (p.good.step (h 0)).add (tendsto_finsetSum s fun q _ => p.good.step (h q))
  filter_upwards [a.eventually_lt_const (lt_add_one _)] with i hi
  exact (i.price.width_le_star 0 s).trans hi.le


lemma bins_small :
    Tendsto (fun n : ℕ => Real.log (Fintype.card (Bin n)) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ (1:ℝ) hn)).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).const_add (1:ℝ))
  rw [zero_mul] at h
  have g := h.add h
  rw [add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [Bin,Gate]
  rw [Real.log_mul (by positivity) (by positivity)]
  field_simp


variable [Finite α]

def reserve (z : Sensor K α) :=
  shadow M z - (2*z.size * Real.log 2 + d.tollLoss z)

lemma surplus_limit (hz : 0 ≤ z.size) (p : d.Rep S) :
    Tendsto (fun i => d.surplus i M z) p.f (𝓝 (d.reserve M z)) := by
  have h := ((d.trim_ideal p (z:=half z) hz).sub (d.trim_ideal p hz)).add_const
    (2*z.size * Real.log 2)
  rw [sub_self,zero_add] at h
  refine ((h.add (d.spill_tendsto hz p)).const_sub (shadow M z)).congr fun i => ?_
  rw [surplus,ideal,ideal, show reach (half z).band = 2*reach z.band by
    simp only [half,reach,← add_div]
    rw [div_div_eq_mul_div]; ring,
    Real.log_mul (by norm_num) (reach_pos _).ne', show (half z).size = z.size from rfl]
  ring


/-- Block returnable at sublinear loss. -/
def Returns (x : Config S K α) : Prop :=
  ∀ᶠ s in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : d.Rep S, ∀ᶠ i in p.f,
    Hunt s (repeatBy (Fin n) (d.raw i x)) (boxes (d.market i) d.σ M n i.t x) (n * ε)


lemma Returns.add {x y : Config S K α} {d : Inner K L} {M}
    (h : d.Returns M x) (g : d.Returns M y) :
    d.Returns M (x+y) := by
  filter_upwards [h,g] with s a b ε hε
  filter_upwards [a _ (half_pos hε), b _ (half_pos hε)] with n a b p
  filter_upwards [a p,b p] with i a b
  rw [map_add,map_add,map_add]
  exact (a.add b).mono (by linarith)

lemma returns_zero : d.Returns M (0 : Config S K α) := by
  refine .of_forall fun _ ε h => .of_forall fun n _ => .of_forall fun i => ?_
  rw [map_zero,map_zero,map_zero]
  exact hunt_refl here_zero (by simp) (by positivity)


variable [Nonempty α] {x : Config S K α}

lemma returns_record (p : S.Site) (f : α → β) :
    d.Returns M (record p f) := by
  filter_upwards [eventually_finset_mem_atTop p] with s h ε hε
  refine .of_forall fun n _ => .of_forall fun i => ?_
  rw [raw_record,boxes_record, repeatBy_stamp]
  exact hunt_refl (here_stamp h _) rfl (by positivity)


lemma returns_sensor (hz : 0 ≤ z.size) (hr : 0 < d.reserve M z) :
    d.Returns M (sensor (S:=S) z) := by
  filter_upwards [eventually_finset_mem_atTop (S.core z.plus),
    eventually_finset_mem_atTop (S.core z.minus)] with s hp hq ε hε
  obtain ⟨W,hW⟩ := d.width_bounded s
  obtain ⟨a,ha,h⟩ := exists_between (lt_min hε hr)
  have hd := sub_pos.mpr (lt_min_iff.mp h).1
  filter_upwards [eventually_gt_atTop 0,
    (bins_small.const_mul W).eventually_lt_const (by rwa [mul_zero] : W*0 < a),
    ((tendsto_const_nhds (x:=gapDrag M z)).div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hd]
    with n hn hb hg p
  have npos : (0:ℝ) < n := by positivity
  have c := (div_lt_iff₀ npos).mp hg
  have g := ((d.trim_ideal p hz).neg.const_mul (n:ℝ)).add_const (gapDrag M z)
  rw [neg_zero,mul_zero,zero_add] at g
  filter_upwards [hW p,g.eventually_lt_const c,
      (d.surplus_limit M hz p).eventually_const_lt (lt_min_iff.mp h).2] with i w g b
  rw [raw_sensor,boxes_sensor]
  refine d.lens_hunt i M hz hp hq ?_ ?_ (mul_le_mul_of_nonneg_left b.le npos.le)
  · rw [← mul_div_assoc,div_lt_iff₀ npos,mul_comm a] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w (Real.log_natCast_nonneg _)) hb
  · linear_combination g.le


lemma returned [NumberField K] (m : Mean (d.Rep S)) (hx : x.Valid) (h : d.Returns M x) :
    Tendsto (fun n => ticket m d.σ M n x) atTop (𝓝 (d.toll m x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩
  swap
  · filter_upwards [eventually_gt_atTop 0] with n hn using (d.ticket_upper M m hn hx).trans_lt hb
  obtain ⟨ε,hε,e⟩ := exists_between (sub_pos.mpr ha)
  obtain ⟨s,hs⟩ := h.exists
  filter_upwards [eventually_gt_atTop 0,hs _ hε] with n hn g
  suffices d.toll m x ≤ ticket m d.σ M n x + ε by linarith
  refine ((d.quote_spot m hx).le' ((peak_quote M hn d m hx).add (quote_const ..))) fun p => ?_
  filter_upwards [g p] with i h
  obtain ⟨y,hy,_,b,eb,lo⟩ := h.offer here_zero (by rw [zero_add]; exact d.block_spot i n hx)
  rw [zero_add] at eb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  rw [mul_add]
  exact lo.trans (add_le_add (EReal.coe_le_coe_iff.mp (eb.ge.trans (le_peak hn hx.sep hy))) le_rfl)


def flat (r : ℝ) : Mesh where
  gap _ _ := max 1 r
  pos _ _ := lt_max_of_lt_left zero_lt_one


omit [Nonempty α] in
lemma reserve_eventually (hz : 0 < z.size) :
    ∀ᶠ r in atTop, 0 < d.reserve (flat r) z := by
  let c := 2*z.size * Real.log 2 + d.tollLoss z
  filter_upwards [eventually_gt_atTop (c * 2 / z.size / z.band.a)] with r hr
  rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,← div_lt_iff₀ hz,← div_lt_iff₀ z.band.pos]
  exact lt_max_of_lt_right hr


lemma returns_flat (hx : Strict x) :
    ∀ᶠ r in atTop, d.Returns (flat r) x := by
  induction x using Config.induction_on
  case add f g =>
    filter_upwards [f (strict_add.mp hx).1,g (strict_add.mp hx).2] with r a b using a.add b
  case zero => exact .of_forall fun _ => d.returns_zero _
  case record => exact .of_forall fun _ => d.returns_record _ _ _
  case mask =>
    rw [Config.mask,strict_sensor] at hx
    filter_upwards [d.reserve_eventually hx] with r h using d.returns_sensor _ hx.le h


def ratio (b : Band) (m : ℝ) :=
  Real.log 2 + Real.log ((m*b.a+b.b)/(b.a+b.b))
end Inner


/-- Standard cold return mesh. -/
def standard : Mesh where
  gap b m := max 1 (4 * (Inner.ratio b m + 1) / b.a)
  pos _ _ := lt_max_of_lt_left zero_lt_one

namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

variable [Finite α] (hk : d.k = 0)

include hk


lemma reserve_standard (hz : 0 < z.size) :
    0 < d.reserve standard z := by
  rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,tollLoss,d.dust_zero hk,loss_unit]
  have h : 4 * (ratio z.band (count z.read) + 1) / z.band.a ≤ standard.step z :=
    le_max_right _ _
  rw [div_le_iff₀ z.band.pos] at h
  unfold ratio at h
  linear_combination z.size * h + 4*hz


lemma returns_standard [Nonempty α] {x : Config S K α} (hx : Strict x) :
    d.Returns standard x := by
  induction x using Config.induction_on
  case add f g => exact (f (strict_add.mp hx).1).add (g (strict_add.mp hx).2)
  case zero => exact d.returns_zero _
  case record => exact d.returns_record _ _ _
  case mask =>
    rw [Config.mask,strict_sensor] at hx
    exact d.returns_sensor _ hx.le (d.reserve_standard hk hx)
