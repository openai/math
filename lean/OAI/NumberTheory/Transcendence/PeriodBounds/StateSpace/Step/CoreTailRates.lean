module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropTail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay

/-!
# Length and localization bounds from tails
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace TailRate

variable [AmbientSpace.AmbientFacts] [CoreLaw]
variable [Digit] {ι : Type} [Finite ι]

open AmbientSpace (embed dist_embed restrict_lim)

section
variable [DigitBand.CropFacts]

lemma tails_close (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {S : ℝ} {j k : ℤ},
      -(j : ℝ) ≤ K * max 1 S → (k : ℝ) ≤ K * max 1 S →
      ∀ {x : StateSpace A t ι}, x.Tails a .low j → x.Tails a .high k → x.Close b S := by
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [Bond.ample (2*K), a.wait 2 (by decide),
    (a.decay_fee.half.const_mul 4).major]
    with b ample wait major A _ _ t S j k hj hk x lx hx n hn
  have hw := (wait hn).waited
  have ij : -(n:ℤ) ≤ j - (n/2:ℕ) := by
    have : -2*j ≤ n := by
      exact_mod_cast (show -2*(j:ℝ) ≤ n by linarith only [ample hn, hj])
    omega
  have ik : k + (n/2:ℕ) ≤ (n:ℤ) := by
    have : 2*k ≤ n := by
      exact_mod_cast (show 2*(k:ℝ) ≤ n by linarith only [ample hn, hk])
    omega
  refine ⟨x.restrict _, caps_restrict _ _, ?_⟩
  have p := tendsto_restrict x
  refine le_of_tendsto (p.dist (((AmbientSpace.isometry_embed _).continuous.tendsto _).comp
    (restrict_lim (radial n) (lives x) p (.of_forall fun _ => AmbientSpace.embed_lives _)))) ?_
  filter_upwards [eventually_ge_atTop (radial n)] with B h
  rw [Function.comp_apply, AmbientSpace.restrict_le_embed h, ← AmbientSpace.embed_grow h, dist_embed]
  refine (DigitBand.dist_grow_crop h
    (DigitBand.splitsLow_weaken (lx B _ hw) (fun _ => ij))
    (DigitBand.splitsHigh_weaken (hx B _ hw) (fun _ => ik))).trans ?_
  linarith only [major n]

-- Combining also Rep/Limits.
lemma tail_joint (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t ι} {j : ℤ},
      (∀ {v : EReal}, Tendsto (fun n => ((radial n).len t (x.rho n) : EReal)) atTop (𝓝 v) →
        (x.Tails a .low j → v ≤ (↑((AmbientSpace.step A t ι j).length + K) : EReal)) ∧
        (x.Tails a .high j → (↑((AmbientSpace.step A t ι j).length - K) : EReal) ≤ v)) ∧
      (x.Tails a .low j → x.Tails a .high j → dist x.val (AmbientSpace.step A t ι j) ≤ K) := by
  obtain ⟨K,g⟩ := DigitBand.tail_bounds (ι := ι) w a
  refine ⟨K, fun {A} _ _ {t} hw {x j} => ?_⟩
  have l (n) := g hw (caps_restrict (radial n) x) j
  let p := AmbientSpace.step A t ι j
  have px : p.Lives := AmbientSpace.step_lives _
  have e : Tendsto (fun n => (radial n : DigitBand ι).len t ((radial n).step A t j))
      atTop (𝓝 p.length) := by
    let c : ι → ℤ := fun _ => j
    have h := AmbientSpace.steps_embed (A := A) (t := t)
      (B := fun _ => Region.point j) c (fun _ => le_rfl) (fun _ => le_rfl)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_radial.eventually
      (AmbientSpace.eventually_length_embed (t := t)
        ((DigitBand.steps (fun _ => Region.point j) A t c)))] with n hn
    rw [← h, AmbientSpace.restrict_steps] at hn
    exact hn.symm
  constructor
  · intro v h
    exact ⟨fun a => le_of_tendsto_of_tendsto h (EReal.tendsto_coe.mpr (e.add_const _))
        (.of_forall fun n => EReal.coe_le_coe ((l n).1 (a _))),
      fun a => le_of_tendsto_of_tendsto (EReal.tendsto_coe.mpr (e.sub_const _)) h
        (.of_forall fun n => EReal.coe_le_coe ((l n).2.1 (a _)))⟩
  · intro a b
    refine le_of_tendsto ((tendsto_rho x).dist (AmbientSpace.tendsto_rho px))
      (.of_forall fun n => ?_)
    rw [dist_embed, AmbientSpace.rho]
    rw [AmbientSpace.restrict_step]
    exact (l n).2.2 (a _) (b _)

lemma tail_bounds (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t ι} {j : ℤ},
      ((Tendsto (fun n => (radial n).len t (x.rho n)) atTop (𝓝 x.length)) →
        (x.Tails a .low j → x.length ≤ (AmbientSpace.step A t ι j).length + K) ∧
        (x.Tails a .high j → (AmbientSpace.step A t ι j).length - K ≤ x.length)) ∧
      (x.Tails a .low j → x.Tails a .high j → dist x.val (AmbientSpace.step A t ι j) ≤ K) := by
  obtain ⟨K,g⟩ := tail_joint (ι := ι) w a
  refine ⟨K, fun {_} _ _ {_} hw {_ j} => ⟨fun h => ?_, (g hw).2⟩⟩
  have b := (g hw (j := j)).1 (EReal.tendsto_coe.mpr h)
  exact ⟨fun l => EReal.coe_le_coe_iff.mp (b.1 l), fun u => EReal.coe_le_coe_iff.mp (b.2 u)⟩

end

variable [DigitBand.CropFacts] [UniformLengthLaw]

omit [CoreLaw] in
lemma close_bounds (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
      |x.length| ≤ K * max 1 S ∧
      dist x.val (AmbientSpace.step A t ι 0) ^ 2 ≤ K * max 1 S := by
  obtain ⟨b,r⟩ := length_rate (ι := ι) a a
  let m : ℝ := (a+b).delay
  let C : ℝ := Nat.card ι * 2 * Real.log Digit.val
  have c : 0 ≤ C := mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast Digit.prime.one_lt.le))
  have m0 : 0 ≤ m := by unfold m; positivity
  let D := C * (m+1)
  have d : 0 ≤ D := mul_nonneg c (by positivity)
  let K := b.amp + 2*w*D
  let J := 2*a.amp^2 + 2*(2*w)^2*D
  refine ⟨max K J, fun {A} _ _ {t} hw {S x} hx => ?_⟩
  have w0 := t.width_nonneg.trans hw
  let n := ⌈m * max 1 S⌉₊
  have sn : 0 ≤ max 1 S := by positivity
  have hn : (a+b).Ready S n := Nat.le_ceil _
  obtain ⟨ha,hb⟩ := Bond.ready_add.mp hn
  obtain ⟨y,ky,dy⟩ := hx _ ha
  have gap := (r hx hb le_rfl (radial_mono (by omega))).2 y dy
  let v := √(width (box ι n))
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have v2 : v ^ 2 ≤ D * max 1 S := by
    rw [show v ^ 2 = C * n by
      unfold v C
      rw [Real.sq_sqrt (width_nonneg _), box, width_radial]
      ring]
    unfold D
    rw [mul_assoc C (m+1)]
    refine mul_le_mul_of_nonneg_left ?_ c
    refine (Nat.ceil_lt_add_one (mul_nonneg m0 sn)).le.trans ?_
    linarith only [le_max_left 1 S]
  have dd : dist y ((radial n).step A t 0) ≤ 2 * w * v := by
    refine (DigitBand.TailExpense.to_step hw ky (k := 2*n) (by simp) 0).trans ?_
    simp only [DigitBand.TailExpense.speed, v, box, width_radial]
    push_cast
    linarith only
  constructor
  · have z : |(radial n).len t y| ≤ 2 * w * v ^ 2 := by
      refine ((A.lipschitz_length _).dist_le_mul ..).trans ?_
      exact (mul_le_mul_of_nonneg_left dd v0).trans_eq (by ring)
    refine le_trans (b := K * max 1 S) ?_ (by gcongr; exact le_max_left ..)
    unfold K
    rw [abs_le] at z gap ⊢
    have := (b.fee_le n).trans (le_mul_of_one_le_right b.amp_nn (le_max_left 1 S))
    constructor <;>
      linarith only [z, gap, this, mul_le_mul_of_nonneg_left v2 w0]
  · have p : AmbientSpace.step A t ι 0 = embed t ((radial n).step A t 0) :=
      AmbientSpace.steps_embed _ (DigitBand.radial_zero n).1 (DigitBand.radial_zero n).2
    rw [p]
    have h := dist_triangle x.val (embed t y) (embed t ((radial n).step A t 0))
    rw [dist_embed] at h
    refine (pow_le_pow_left₀ dist_nonneg
      (h.trans (add_le_add (dy.trans (a.fee_le _)) dd)) 2).trans ?_
    refine le_trans (b := J * max 1 S) ?_ (by gcongr; exact le_max_right ..)
    unfold J
    linarith only [sq_nonneg (a.amp - 2*w*v),
      le_mul_of_one_le_right (sq_nonneg a.amp) (le_max_left 1 S),
      mul_le_mul_of_nonneg_left v2 (sq_nonneg w)]

end TailRate

theorem UniformTailLaw.of_prerequisites [AmbientSpace.AmbientFacts] [CoreLaw]
    [DigitBand.CropFacts] [UniformLengthLaw] : UniformTailLaw where
  tails_close := TailRate.tails_close
  tail_bounds := TailRate.tail_bounds
  close_bounds := TailRate.close_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
