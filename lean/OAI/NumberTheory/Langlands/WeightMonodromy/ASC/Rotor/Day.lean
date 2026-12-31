module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Roll
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Wiring

/-! From P8 exact winding payment to saturation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding _root_.MeasureTheory ProbabilityTheory

theorem Motion.run_law {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {w : ℝ} (m : Motion w) (x : Score2 L) :
    (m.run x).law = x.law.map m.age := by
  exact (x.realizes.map m.age m.mono).law

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {d : Drum R K} {h : M.Valid} {A : Alphabet}
  {L : Attrition R K} {J : (d.shell M A).Cut → ℝ} {c : ℝ} {x : K.G → S.Flag A}

/-- Exact slot loss payment gives wet ages. -/
theorem wet_pay (scalar : d.Scalar L c) (gauss : ∀ g, (x g).law = gaussianReal 0 1)
    (m : Motion d.w)
    (pay : Pays d.bundle (M.r.tile A) d.slot (fun g => send h (x g)) L J d.I
      (fun _ => m.age)) :
    Wet d.w c (d.cash h L J) (fun g => m.run (x g)) where
  ages g := m.ages _
  law g g' := by simp only [Motion.run_law, gauss]
  paid g := by
    rw [Score.pair_self_eq_integral, m.run_law, gauss,
      integral_map m.mono.measurable.aemeasurable (by fun_prop), ← integral_const_mul]
    rw [cash, leak, eq_iSup, strands_run]
    exact le_trans (le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun t => (scalar _ (m.range t)).symm))) pay.pays

omit [Ambient R] in
private theorem eligible {s : ℝ} (pos : 0 ≤ s) (m : Motion d.w)
    (lip : LipschitzWith 1 m.age) :
    Eligible d.I d.w (d.I.upper * s) (fun _ : K.G => d.w) (fun _ => (m.fast pos).age) where
  mass := d.stamps_fit
  nonneg _ t := ((m.fast pos).range t).1
  le _ t := ((m.fast pos).range t).2
  mono _ := (m.fast pos).mono
  lip _ {t u} tu := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ d.I.upper_pos.le
    rw [← abs_of_nonneg (sub_nonneg.mpr tu)]
    exact (le_abs_self _).trans (m.fast_lip pos lip u t)

/-- Winding payment at Lipschitz threshold `upper*s` buys saturation
on scaled-up unit tags. -/
theorem soak_pay (scalar : d.Scalar L c) (gauss : ∀ g, (x g).law = gaussianReal 0 1)
    {s : ℝ} (pos : 0 ≤ s) {P : ℝ} (band : d.I.len ≤ P)
    (pay : Paying d.bundle (M.r.tile A) d.slot (fun g => send h (x g)) L J P d.w
      (d.I.upper * s)) :
    Soak d.w c (d.cash h L J) (fun g => (x g).scale s) := by
  intro m lip
  simp_rw [m.run_scale _ pos]
  exact wet_pay scalar gauss (m.fast pos) (pay d.I band (eligible pos m lip))

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Graph saturation from high WindPay. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

open ArithmeticGeometry.Langlands

variable {R : Arith} {K : GField} {d : Drum R K}

theorem brief (p : Nat.Primes) : d.I.len ≤ logPrime p :=
  d.I.len_le.trans (le_trans (by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)])
    (log_two_le_logPrime p))

private theorem threshold {p : Nat.Primes} {b θ v τ : ℝ}
    (scale : (2 * |b| * logPrime p) * d.I.lower ≤ τ) (pos : 0 < θ) (hv : 0 < v) :
    b * (d.I.upper * (θ*v)) * logPrime p / v ≤ τ * θ := by
  rw [div_le_iff₀ hv]
  have := logPrime_pos p
  have := d.I.upper_pos
  calc
    _ ≤ |b| * ((2*d.I.lower) * (θ*v)) * logPrime p := by
      gcongr
      · exact le_abs_self b
      · exact d.upper
    _ = ((2 * |b| * logPrime p) * d.I.lower) * θ * v := by ring
    _ ≤ _ := by gcongr

variable [Ambient R] {S : Static} {M : Mount S R} {h : M.Valid} {C : Climate S}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {n : ℕ} {I : Type} {r : Recipe K.G I}

theorem soak_ping (hc : Breeze C) (enc : Encoding ρ n K r) (pos : 0 < r.theta)
    (i : I) {p : Nat.Primes} (hp : p.val = ℓ)
    {L : Attrition R K} {c : ℝ} (scalar : d.Scalar L c)
    {b τ : ℝ} (ht : 0 < τ) (scale : (2 * |b| * logPrime p) * d.I.lower ≤ τ)
    {J : (d.shell M (r.Hot.prod (r.Phase i))).Cut → ℝ}
    (pay : WindPay (pattern h C) ρ b p K d.w d.bundle d.slot n (τ * r.theta)
      (hub r) (tip r i) L J) :
    Soak d.w c (d.cash h L J) (ping r i C) := by
  have card : 1 < Nat.card (r.Phase i) := enc.card_tip i
  have v := volts_pos card
  have ω := @pay _ _ (enc.high hp i (mul_pos ht pos)
    (mul_pos d.I.upper_pos (mul_pos pos v)) (threshold scale pos v))
  simp_rw [inv_inv, pattern_graph] at ω
  have hpay := soak_pay scalar (fun g => hc.tap_law card (feedPort _ _ (far r i g)))
    (mul_pos pos v).le (brief p) ω
  simp_rw [hc.tap_scale card pos.le] at hpay
  exact hpay

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! High price bound by exact loss saturation. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {I : Type} [Finite I] {r : Recipe K.G I} {C : Climate S}
  {d : Drum R K} {h : M.Valid} {L : Attrition R K} {J : d.Fee M r.Hot}
  {t : Fork M.r r.stock} {c a τ B : ℝ}

/-- High sensor price bound given payment on normalized graph markers. -/
theorem day (hc : Breeze C) (hf : r.Frame C B)
    (calm : d.Calm h L c a)
    (co : d.Consistent h L J) (qu : d.Quiet h r C J)
    (price : d.Adjust h r C J t τ)
    (ht : 0 ≤ τ) (i : I)
    (pay : Soak d.w c (d.cash h L (J (.left _ _))) (ping r i C))
    {z : ℝ} (ge : 10 ≤ z) (bound : a ≤ z)
    (m : Motion d.w) (lip : LipschitzWith 1 m.age) :
    d.bay.price t.full (fun g u => M.trait (((r.palette C).y i g).ge u)) m.age ≤
      ↑(z * (d.I.lower * d.w^2 + τ / Nat.card I) : ℝ) := by
  have pool : Liquid d.w c (d.leak h L) (d.cash h L (J r.hot)) (r.listen i) := {
    toMelt := calm.melt _
    blend := co.blend r.hot
    plain := fun g _ hx => by rw [cash, qu.common i g hx, add_zero] }
  have sensor := Liquid.sensor r i pool pay (by
    intro u hu
    unfold cash
    rw [calm.pad _ hu]
    rw [← co.pad _ (relay r i) hu, relay_left])

  let y := (r.palette C).y i
  let x := fun g => m.run (y g)
  let F := C.tag r.hot (-r.theta)
  have paid : Wet d.w c (d.cash h L (J r.hot)) x := sensor m lip
  have dra : draft d.I.len x (F.scale τ) ≤ τ * (10 / Nat.card I) := by
    refine draft_high d.I.len_pos.le d.len.le (by positivity) ht m lip y F ?_ (hf.y_hot i)
    intro g
    have hy : y g ∈ Set.range C.embed := resonant_mem hc.toValid _ _ _
    obtain ⟨p, ep⟩ := hy
    obtain ⟨q, eq⟩ := show F ∈ Set.range C.embed from hc.tag_mem _ _
    rw [← ep, ← eq]
    exact hc.gaussianPair p q
  have eq : d.link h x =
      d.bay.coil t.full (fun g u => M.trait (((r.palette C).y i g).ge u)) m.age :=
    d.link_run h m y
  rw [Bay.price, ← eq]
  refine (price.full_le paid.ages).trans ?_
  refine (add_le_add (calm.price paid.ages paid.law 1) le_rfl).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  calc
    _ ≤ a * (d.I.lower * d.w^2) + τ * (10 / Nat.card I) := by
      have cover := paid.paid 1
      unfold cash at cover
      change _ + (draft _ x (F.scale τ) - _) ≤ _
      linarith
    _ = a * (d.I.lower * d.w^2) + 10 * (τ / Nat.card I) := by ring
    _ ≤ _ := by have := d.I.lower_pos; rw [mul_add]; gcongr

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
