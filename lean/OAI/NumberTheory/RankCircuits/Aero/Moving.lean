module

public import OAI.NumberTheory.RankCircuits.Aero.Hub
public import OAI.NumberTheory.RankCircuits.Aero.Lift

/-! # Convexity of inner costs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


namespace Inner

variable (d : Inner K L) {t : ℝ} (ht : t ∈ Set.Icc 0 1)

def tween (x y : Sensor K α) (t : ℝ) : Sensor K α :=
  ⟨x.band, x.read, (1-t)*x.center+t*y.center, (1-t)*x.size+t*y.size⟩

private lemma lens_couple {x y : Sensor K α} (hb : x.band = y.band)
    (h : x.read = y.read) (hx : 0 ≤ x.size) (hy : 0 ≤ y.size) :
    ∃ fee, ∀ p : d.Rep S,
      Tendsto fee p.f (𝓝 0) ∧ ∀ᶠ i in p.f,
        Convoy (d.window ht i) (d.lens i x) (d.lens i y) (d.lens i (tween x y t)) (fee i) := by
  let z := tween x y t
  have hz : 0 ≤ z.size :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  refine ⟨fun i => -d.trim i z - ((1-t)*(-d.trim i x)+t*(-d.trim i y)), fun p => ⟨?_,?_⟩⟩
  · have hh := ((d.trim_ideal p hz).neg.sub (((d.trim_ideal p hx).neg.const_mul (1-t)).add
      ((d.trim_ideal p hy).neg.const_mul t)))
    simp only [neg_zero,mul_zero,add_zero,sub_zero] at hh
    apply hh.congr
    intro
    simp only [ideal,z,tween,hb]
    ring
  filter_upwards [d.core_path ht p x.plus y.plus,d.core_path ht p x.minus y.minus] with i a b
  have g : Convoy (d.window ht i) (d.openSensor i x) (d.openSensor i y) (d.openSensor i z) 0 := by
    unfold openSensor
    rw [show d.signal y = d.signal x by funext; simp [signal,h]]
    apply convoy_scope
    · simp only [front,(show z.plus = (1-t)*x.plus+t*y.plus by simp [z,tween,Sensor.plus]; ring)]
      exact a
    · simp only [rear,show z.minus = (1-t)*x.minus+t*y.minus by simp [z,tween,Sensor.minus]; ring]
      exact b
    · simp [front,z,tween,hb]; ring
    · simp [rear,z,tween,hb]; ring
  simpa only [zero_add] using! g.add (convoy_coin (-d.trim i x) (-d.trim i y) (-d.trim i z))


variable [Finite α] [Nonempty α]

lemma stasis (i : d.State S) (x : Config S K α) :
    Convoy (d.window ht i) (d.raw i x) (d.raw i x) (d.raw i x) 0 := by
  induction x using Config.induction_on with
  | zero => rw [map_zero]; exact convoy_zero
  | add _ _ a b => rw [map_add]; exact a.plus b
  | record => rw [raw_record]; exact convoy_stamp_refl ..
  | mask =>
    rw [raw_sensor,lens]
    exact (convoy_scope_refl ..).plus (convoy_coin_refl _)


variable {x y z : Config S K α}

lemma couple (hx : x.Good) (hy : y.Good) (h : Mix t x y z) :
    ∃ fee, ∀ p : d.Rep S,
      Tendsto fee p.f (𝓝 0) ∧ ∀ᶠ i in p.f,
        Convoy (d.window ht i) (d.raw i x) (d.raw i y) (d.raw i z) (fee i) := by
  induction h with
  | refl x =>
    exact ⟨_,fun _ => ⟨tendsto_const_nhds,.of_forall fun i => d.stasis ht i x⟩⟩
  | add _ _ a b =>
    rw [good_add] at hx hy
    obtain ⟨f,hf⟩ := a hx.1 hy.1
    obtain ⟨g,hg⟩ := b hx.2 hy.2
    refine ⟨fun i => f i + g i, fun p => ⟨by simpa using (hf p).1.add (hg p).1,?_⟩⟩
    filter_upwards [(hf p).2,(hg p).2] with i u v
    simpa only [map_add] using u.add v
  | @mask b f c s c' s' =>
    simp only [raw_sensor,Config.mask]
    exact d.lens_couple ht rfl rfl (good_mask.mp hx) (good_mask.mp hy)
  | @record l r m _ f h =>
    refine ⟨fun i => d.gap ht l r m i * rangeLog f, fun p =>
      ⟨by simpa using (d.gap_tendsto ht p h).mul_const (rangeLog f), .of_forall fun i => ?_⟩⟩
    rw [raw_record,raw_record,raw_record]
    exact convoy_stamp (d.lane ht i l r) f m


include ht in
lemma toll_convex (m : Mean (d.Rep S)) (hx : x.Valid) (hy : y.Valid) (h : Mix t x y z) :
    d.toll m z ≤ (1-t)*d.toll m x + t*d.toll m y := by
  obtain ⟨fee,hf⟩ := d.couple ht hx.good hy.good h
  have hz := h.valid ht hx hy
  refine ((d.quote_spot m hz).le' ((((d.quote_spot m hx).const_mul _).add
    ((d.quote_spot m hy).const_mul _)).add (quote m fun p => (hf p).1)) ?_).trans_eq (add_zero _)
  intro p
  filter_upwards [(hf p).2] with i g
  rw [← EReal.coe_le_coe_iff,d.spot_coe hz]
  exact g.le _ (d.spot_coe hx i).ge (d.spot_coe hy i).ge
