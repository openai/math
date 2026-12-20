module

public import OAI.NumberTheory.RankCircuits.Aero.Loss
public import OAI.NumberTheory.RankCircuits.Aero.Hub

/-! # Newton record recovery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def count {B : Type} (f : α → B) : ℝ := Nat.card (Set.range f)

lemma count_nn {B : Type} (f : α → B) : 0 ≤ count f := Nat.cast_nonneg _

namespace Inner

variable (d : Inner K L) (i : d.State S) {M r : ℝ}

def soft (z : Sensor K α) (M r : ℝ) :=
  (M * z.size * z.band.a + r) / i.t

def weak (z : Sensor K α) (M r : ℝ) :=
  pulse (d.price i) (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z)

def leakage (z : Sensor K α) (M r : ℝ) :=
  d.trim i z - d.weak i z M r + d.soft i z M r

variable {z : Sensor K α}

lemma leakage_tendsto (hz : 0 ≤ z.size) (hm : 0 ≤ M) (hr : 0 ≤ r) (p : d.Rep S) :
    Tendsto (fun i => d.leakage i z M r) p.f (𝓝 (loss z.band M r z.size)) := by
  have hw := (d.trim_limit p hz).sub
    (d.hinge_sensor p hz (fun h => burden_pos z.band hm hr h))
  have hc : Tendsto (fun i => d.soft i z M r) p.f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (high p)
  have h := hw.add hc
  rw [add_zero,loss_id z.band hm hr hz] at h
  apply h.congr
  intro i
  rw [leakage,weak,sub_sub_sub_cancel_right,pulse]
  congr 3
  simp [rear,soften,soft,burden]; ring


private lemma low_soft (hz : 0 ≤ z.size) (hm : 0 ≤ M) (hr : 0 ≤ r) :
    Low (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z) := by
  rcases hz.eq_or_lt with e|e
  · rcases hr.eq_or_lt with g|g
    · right; simp [soften,soft,front,rear,Sensor.plus,Sensor.minus,← e,← g]
    · left; simpa [soften,soft,rear,← e] using div_pos g (d.tpos i)
  left
  exact lt_of_le_of_lt (neg_nonpos.mpr
    (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hm hz) z.band.pos.le) hr) (d.tpos i).le))
    (div_pos (mul_pos e z.band.pos') (d.tpos i))


variable [Finite α] [Nonempty α]

lemma decode (hz : 0 ≤ z.size) [Fintype β] [Nonempty β]
    (f : α → β) (g : β → 𝓞 K) (hg : Function.Injective g) (he : z.read = g ∘ f)
    (hr : 0 ≤ r)
    (hb : ∀ a, d.k * Real.log (d.v (delta (fun b => d.σ (g b)) a)) ≤ r) :
    stamp (d.market i) (S.core z.plus) f ≤
      d.lens i z + coin (d.leakage i z (Nat.card β) r) := by
  let x := fun b => d.σ (g b)
  have hx : Function.Injective x := fun _ _ h => hg (Subtype.ext (d.σ.injective h))
  have h := recover (d.price i) hx (fun _ => d.integral i _) (d.low_front i hz)
    (fun a => by
      rw [d.log_w,front,soft]
      simp only [mul_neg,sub_neg_eq_add,mul_div_assoc',← add_div]
      exact div_le_div_of_nonneg_right
        ((add_le_add (hb a) le_rfl).trans (by rw [←mul_assoc,add_comm])) (d.tpos i).le)
    (d.low_soft i hz (Nat.cast_nonneg (Nat.card β)) hr) f
  rw [show x ∘ f = d.signal z by funext; simp [x,signal,he]] at h
  rw [coin_move,add_assoc,← map_add] at h
  rw [lens,add_assoc,← map_add,leakage,weak,
    show ∀ a b c : ℝ, -a + (a-b+c) = c+ -b by intros; ring]
  exact h


omit [Nonempty α] in
def dust (f : α → 𝓞 K) : ℝ :=
  letI := Fintype.ofFinite (Set.range f)
  ∑ a : Set.range f,
    |d.k * Real.log (d.v (delta (fun b : Set.range f => d.σ b.val) a))|

omit [Nonempty α] in
lemma dust_nn (f : α → 𝓞 K) : 0 ≤ d.dust f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [Nonempty α] in
@[simp] lemma dust_zero (h : d.k = 0) (f : α → 𝓞 K) : d.dust f = 0 := by simp [dust,h]

def spill (z : Sensor K α) :=
  d.leakage i z (count z.read) (d.dust z.read)

def tollLoss (z : Sensor K α) :=
  loss z.band (count z.read) (d.dust z.read) z.size

omit [Nonempty α] in
lemma spill_tendsto (hz : 0 ≤ z.size) (p : d.Rep S) :
    Tendsto (fun i => d.spill i z) p.f (𝓝 (d.tollLoss z)) :=
  d.leakage_tendsto hz (count_nn _) (d.dust_nn _) p

lemma decode_lens (hz : 0 ≤ z.size) :
    stamp (d.market i) (S.core z.plus) z.read ≤ d.lens i z + coin (d.spill i z) := by
  let := Fintype.ofFinite (Set.range z.read)
  refine (stamp_mono _ (fun a b => congrArg Subtype.val)).trans
    (d.decode i hz (Set.rangeFactorization _) _ Subtype.val_injective rfl (d.dust_nn _) ?_)
  intro a
  refine (le_abs_self _).trans ?_
  dsimp [dust]
  exact Finset.single_le_sum (f:=fun a => |d.k * Real.log (d.v (delta (fun b : Set.range z.read => d.σ b.val) a))|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

variable (m : Mean (d.Rep S)) {x : Config S K α}

lemma toll_decode (hx : x.Valid) (hz : 0 ≤ z.size) :
    d.toll m (x + record (S.core z.plus) z.read) ≤ d.toll m (x + sensor z) + d.tollLoss z :=
  d.toll_le_pay m hx.record (hx.add (good_sensor.mpr hz))
    (quote m (d.spill_tendsto hz)) (fun i => by
      rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
      exact add_le_add le_rfl (d.decode_lens i hz))

lemma toll_encode (hx : x.Valid) (hz : 0 ≤ z.size) :
    d.toll m (x + sensor z) ≤ d.toll m (x + record (S.core z.plus) z.read) := by
  rw [← d.toll_held m hz holds_record.add_left,add_right_comm]
  exact d.toll_mono m (hx.add (good_sensor.mpr hz)) good_record

lemma toll_mask_zero (hx : x.Valid) (b f c) :
    d.toll m (x + Config.mask b f c 0) = d.toll m (x + record (S.core c) f) := by
  let z : Sensor K α := ⟨b,f,c,0⟩
  have h : 0 ≤ z.size := le_rfl
  have := d.toll_decode m hx h
  rw [show d.tollLoss z = 0 from loss_zero _,add_zero] at this
  simpa [z,Sensor.plus] using le_antisymm (d.toll_encode m hx h) this


lemma decode_bit (hz : 0 ≤ z.size) (f : α → Bool)
    (he : z.read = fun i => if f i then 1 else 0) :
    stamp (d.market i) (S.core z.plus) f ≤ d.lens i z + coin (d.leakage i z 2 0) := by
  let g (b : Bool) : 𝓞 K := if b then 1 else 0
  rw [show (2:ℝ) = Nat.card Bool by simp]
  refine d.decode i hz f g ?_ he le_rfl ?_
  · rintro (_|_) (_|_) <;> simp [g]
  have h : UnitCode d.v (fun b => d.σ (g b)) :=
    ⟨fun _ => d.small _, by rintro (_|_) (_|_); all_goals simp [g]⟩
  intro a
  rw [h.delta,Real.log_one,mul_zero]
