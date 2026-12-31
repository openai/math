module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Pattern
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Link
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.CropTransfer
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Voltage scales in a recipe. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity
variable {S : Static} {G I : Type} [Finite I]
  {C : Climate S} {r : Recipe G I} {B : ℝ}

def amplitude (r : Recipe G I) := r.theta * volts r.Hot

omit [Finite I] in
theorem amp_sq : amplitude r ^ 2 = r.theta^2 * Real.log (Nat.card r.Hot) := by
  rw [amplitude, mul_pow, volts_sq]

theorem amp_one (hf : r.Frame C B) : 1 ≤ amplitude r := by
  have hn : 0 ≤ amplitude r := by have := hf.theta_pos; unfold amplitude volts; positivity
  nlinarith [amp_sq (r := r), hf.hot]

theorem amp_limit (hf : r.Frame C B) : amplitude r ^ 2 ≤ B^2 := by
  rw [amp_sq]
  apply le_trans _ hf.core
  have : 0 < (Nat.card r.Hot : ℝ) := by exact_mod_cast Nat.card_pos (α := r.Hot)
  gcongr
  let f : r.stock.core → r.Hot := fun x => x.1
  exact Nat.card_le_card_of_surjective f fun x => ⟨(x, Classical.ofNonempty), rfl⟩

theorem amp_le (hf : r.Frame C B) (hb : 1 ≤ B) : amplitude r ≤ B := by
  nlinarith [amp_limit hf]

/-- Normalized low markers. -/
def signal (r : Recipe G I) (C : Climate S) (g : G) : S.Flag r.stock.core :=
  tap C (r.rod g)

def signal' (r : Recipe G I) (C : Climate S) (g : G) : S.Flag r.Lock :=
  tap C (feedPort _ _ (root r g))

def tone (r : Recipe G I) (C : Climate S) : S.Flag r.stock.core :=
  C.tag (.left r.Hot _) (-(1 / volts r.Hot))

namespace Breeze

variable (hc : Breeze C)
include hc

theorem pad (g : G) : S.run (jack r) (signal' r C g) = signal r C g := by
  rw [signal', tap, ← Climate.tag_trans]
  exact hc.tap_exact (jack_rod r g)

theorem tone_mean : (tone r C).mean = 0 := by
  erw [tone, Score.mean, hc.tag_law]
  exact ProbabilityTheory.integral_id_gaussianReal

variable (card : 1 < Nat.card r.Hot)
include card

theorem tone_sq : (tone r C).pair (tone r C) = 1 := by
  erw [tone, hc.tag_sq, neg_sq, div_pow, volts_sq, one_pow,
    div_mul_cancel₀ _ (log_pos card).ne']

theorem signal_sq (g : G) : (signal r C g).pair (signal r C g) = 1 := by
  rw [signal, tap, hc.tag_sq, div_pow, volts_sq, one_pow,
    div_mul_cancel₀ _ (log_pos card).ne']

theorem tone_scale (ht : 0 < r.theta) {τ : ℝ} (hτ : 0 ≤ τ) :
    (tone r C).scale (τ * amplitude r) =
      (C.tag (.left r.Hot _) (-r.theta)).scale τ := by
  have v := volts_pos card
  erw [tone, amplitude, hc.toValid.scale_tag _ _ (by positivity), hc.toValid.scale_tag _ _ hτ]
  field_simp
  rfl

theorem signal_scale (ht : 0 < r.theta) (g : G) :
    (signal r C g).scale (amplitude r) = (r.palette C).k g :=
  hc.tap_scale card ht.le _

end Breeze
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Uncharged low-target cost at the normalized two-hot alphabet. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {I : Type}
  (d : Drum R K) (h : M.Valid) (r : Recipe K.G I) (C : Climate S)

/-- Low winding cost for unit tags on the small alphabet. -/
def Fuel (c : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → CostBound d.bundle (M.r.tile r.Lock) d.slot d.I Set.univ
    (fun g => send h (signal' r C g)) d.w κ d.w 1 2 c

theorem night_eq :
    d.bay.night d.b = (d.bundle.height (d.slot d.slab)).toReal := by
  change -(d.bundle.d (⨆ g, d.bay.slot g d.w)).toReal = _
  rw [d.zone_eq, ← d.slots.neutral.neg_height]
  simp

variable {d h r C} {c : ℝ}

theorem Fuel.spans (f : d.Fuel h r C c) : d.bay.Spans d.b where
  neutral := d.slots.neutral
  mono g := (d.slots.mono.comp (monotone_stamp d.I g)).monotoneOn _
  zero g := by
    change d.slot (stamp d.I g 0) = ⊥
    rw [stamp_zero]
    exact d.slots.slot_zero
  direct := (stamps_fits d.fits).indep d.slots
  rat := by
    change d.bundle.Rational (⨆ g, d.bay.slot g d.w)
    rw [d.zone_eq, ← Bundle.d_ne_bot, ← Bundle.height_ne_top_iff]
    exact (f 1 zero_lt_one).winding.full_fin

theorem Fuel.night (f : d.Fuel h r C c) (hc : 0 < c) :
    d.bay.night d.b ≤ loadFactor c * d.I.lower * d.w^2 := by
  have sc : |(d.bundle.height (d.slot d.slab)).toReal - 1 * d.w * d.slab.moment| ≤
      c * 1 * d.I.lower * d.w^2 * d.I.len * Real.log (2 / d.I.len) :=
    (f 1 zero_lt_one).scalar
  rw [one_mul, mul_one, d.slab_moment, ← d.night_eq] at sc
  have bound : d.w * (d.I.moment * d.w) ≤ d.w * (2*d.I.lower * d.w) := by
    have := d.pos
    gcongr
    linarith [d.moment, d.I.lower_pos]
  exact le_trans (by rw [show d.b.U = d.I.lower from rfl]; linarith [(abs_le.mp sc).2])
    (snowHeight (b := d.b) hc d.I.len_pos)

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
