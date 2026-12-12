module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BudgetTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PlaneEntropy


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open Arena ThetaGates Filter
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open scoped UpperHalfPlane Alphabet

variable {l : Level} {τ : ℍ} {β : Plane ℝ} {b : ThetaGates.Frame} {k R : ℝ}

variable {L : ℝ} {P : ℕ}

private lemma scale (h : 1 ≤ L) (P : ℕ) (g : RadixGauge L k P) :
    |2 * Real.log P - Real.log k| ≤ 2 * Real.log L := by
  have l : 0 < L := by positivity
  have k0 := lt_of_lt_of_le zero_lt_one g.large
  have lo := Real.log_le_log (by positivity) g.low
  have p : (0 : ℝ) < P := pos_of_mul_pos_right (lt_of_lt_of_le (Real.sqrt_pos.2 k0) g.low) l.le
  have hi := Real.log_le_log p g.high
  rw [Real.log_mul l.ne' p.ne', Real.log_sqrt k0.le] at lo
  rw [Real.log_mul l.ne' (by positivity), Real.log_sqrt k0.le] at hi
  rw [abs_le]
  constructor <;> linarith

private lemma area (a : ℕ) [NeZero a] :
    Nat.card (Plane (ZMod a)) = a ^ 2 := by simp [Plane, Nat.card_eq_fintype_card]

private lemma bits (a : ℕ) [NeZero a] :
    width (Plane (ZMod a)) = 2 * Real.log a := by
  unfold width
  rw [area, Nat.cast_pow, Real.log_pow]
  norm_num

variable [Digit] [Alphabet l.S]

-- Strengthening the inequality formerly here with exact
-- equality; reuse as in Compression.Cut.key_shannon.
private lemma fee [ArithmeticCorrectionLaws] (h : P ∣ l.N) (n) :
    shannon (l.read b n) = shannon (l.coarse P) + 2 * Real.log P := by
  have : NeZero P := ⟨(Nat.pos_of_dvd_of_pos h (NeZero.pos _)).ne'⟩
  have : NeZero (l.N/P) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)).ne'⟩
  obtain ⟨e, he⟩ := ArithmeticCorrectionLaws.uniform l P h
  obtain ⟨f, hf⟩ := ArithmeticCorrectionLaws.uniform_read l b n
  have key {X Y : Type} (e : l.S ≃ X × Y) : shannon (fun s => (e s).1) = width X := by
    have := Alphabet.of_equiv e
    have : Alphabet X := .of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
    have : Alphabet Y := .of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
    rw [shannon_equiv e Prod.fst, shannon_fst]
  have h₁ : Refines (l.coarse P) (fun s => (e s).1) := fun s t => (he s t).mp
  rw [shannon_eq h₁ (fun s t => (he s t).mpr), key e,
    ← funext hf, key f, bits, bits, Nat.cast_div h (by exact_mod_cast NeZero.ne _),
    Real.log_div (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _)]
  ring

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped BigOperators

private lemma expect (f : l.S → ℝ) :
    (unif l.S).avg f = 𝔼 s, f s := by
  rw [unif_eq, Law.avg_uniform, Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul]
  ring

@[expose] public def TapeMark.addOn (w z : ℝ) : ℝ := 2 * Real.log w + 30 * z

open TapeMark

omit [Digit] in
private lemma absorb {x y d : ℝ} (d1 : 1 ≤ d)
    (k1 : 1 ≤ k) (L1 : 1 ≤ L)
    (hx : x ^ 2 ≤ 10 * d)
    (hy : y ^ 2 ≤ Real.log k + 2 * Real.log L + 10 * d) :
    x + y ≤ √(Real.log k) + addOn L d := by
  let w := addOn L d - 10 * d
  have w1 : 1 ≤ w := by unfold w addOn; linarith [Real.log_nonneg L1]
  have h : y ≤ √(Real.log k) + w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq, Real.sq_sqrt (Real.log_nonneg k1)]
    have : y ^ 2 ≤ Real.log k + w := by unfold w addOn; linarith
    nlinarith [show 0 ≤ √(Real.log k) * w by positivity]
  dsimp only [w] at h
  nlinarith [sq_nonneg (x - 1)]

private lemma feeSmall (j : l.S → Plane ℤ) {d : ℝ} (hd : 1 ≤ d)
    (small : (𝔼 s, ‖inc (j s)‖^2) ≤ d) : shannon j ≤ 10 * d := by
  refine (plane_entropy (unif _) j (k := 1) le_rfl).trans ?_
  rw [Real.log_one, expect]
  unfold ink
  linarith

-- Adaptation: Audible with free center.
open MeasureTheory in
public structure TapeMark.Score (P : ℕ) (v : Voyage τ β k R (l.starts b τ))
    (z : l.S → ℂ) (C : ℝ) where
  q : ℂ → l.S → ℂ
  a : Circle → l.S → ℂ
  holo : DifferentiableOn ℂ q (Metric.ball 0 1)
  trace : Trace q a
  center : q 0 = z
  d : Circle → ℝ
  int : Integrable d OAI.Analysis.Harmonic.circleMeasure
  mean : (∫ ζ, d ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C
  packet (ζ) : 1 ≤ d ζ ∧
    ∃ (j : l.S → Plane ℤ) (p : l.S → ℂ),
      (∀ s t, l.read b (v.knot ζ) s = l.read b (v.knot ζ) t → j s = j t →
        l.coarse P s = l.coarse P t ∧ p s = p t) ∧
      (𝔼 s, ‖inc (j s)‖^2) ≤ d ζ ∧
      (𝔼 s, ‖p s‖^2) ≤ d ζ ∧
      (∀ s, dist (a ζ s) (p s) ≤ Real.exp (-2*k))

public def TapeMark.sheetMusic {v : Voyage τ β k R (l.starts b τ)} {C}
    (a : l.Audible b P τ v.knot k C) :
    Score P v (l.query P τ) C :=
  { a with }

public lemma TapeMark.stamp [ArithmeticCorrectionLaws] {X : Type*} [PseudoMetricSpace X]
    (read : {S : Type} → (l.S → S) → X) {u : ℝ} (u0 : 0 < u)
    (dist_read : ∀ {S T : Type} {s : l.S → S} {t : l.S → T}, Refines s t →
      (dist (read s) (read t) / u) ^ 2 = shannon s - shannon t)
    (L1 : 1 ≤ L)
    (v : Voyage τ β k R (l.starts b τ)) (g : RadixGauge L k P)
    (dvd : P ∣ l.N) {C : ℝ} {z} (a : Score P v z C)
    (ζ : Circle) :
    moment (a.a ζ) ≤ 4 * a.d ζ ∧
    (∃ p : l.S → ℂ, (𝔼 s, ‖p s‖ ^ 2) ≤ a.d ζ ∧
      (∀ s, dist (a.a ζ s) (p s) ≤ Real.exp (-k)) ∧
      (unif _).CE p (l.read b (v.knot ζ)) ≤ 10 * a.d ζ) ∧
    dist (read (l.read b (v.knot ζ))) (read (l.coarse P)) ≤
      u * (√(Real.log k) + addOn L (a.d ζ)) := by
  let r := l.read b (v.knot ζ)
  obtain ⟨one, j, p, retrieves, small, mp, close⟩ := a.packet ζ
  have small' := feeSmall j one small
  refine ⟨?_, ⟨p, mp, fun s =>
    (close s).trans (Real.exp_le_exp.mpr (by linarith [g.large])), ?_⟩, ?_⟩
  · have q (s) : ‖a.a ζ s‖ ^ 2 ≤ 2 * ‖p s‖ ^ 2 + 2 := by
      have d : ‖a.a ζ s‖ ≤ 1 + ‖p s‖ := by
        rw [← dist_zero_right, ← dist_zero_right (p s)]
        exact (dist_triangle _ (p s) _).trans (add_le_add
          ((close s).trans (Real.exp_le_one_iff.mpr (by linarith [g.large]))) le_rfl)
      nlinarith [sq_nonneg (1 - ‖p s‖), norm_nonneg (a.a ζ s)]
    refine ((unif _).avg_mono fun s _ => q s).trans ?_
    rw [Law.avg_add, Law.avg_const, Law.avg_const_mul, expect]
    linarith
  · have hp : Refines (fun s => (j s, r s)) p :=
      fun s t h => (retrieves _ _ (Prod.mk.inj h).2 (Prod.mk.inj h).1).2
    exact ((unif _).CE_mono' hp.reads).trans (((unif _).CE_le_H ..).trans small')
  · let pair s := (r s, j s)
    have hc : Refines pair (l.coarse P) :=
      fun s t h => (retrieves _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2).1
    have budget : shannon pair ≤ shannon r + 10 * a.d ζ :=
      (shannon_pair_le ..).trans (add_le_add le_rfl small')
    refine (dist_triangle _ (read pair) _).trans ?_
    rw [← div_le_iff₀' u0, add_div]
    apply absorb one g.large L1
    · change (dist (read r) _ / u) ^ 2 ≤ _
      rw [dist_comm, dist_read Refines.fst]
      linarith
    · rw [dist_read hc]
      have cash : shannon r ≤ _ := (fee dvd _).le
      linarith [le_of_abs_le (scale L1 P g)]

private lemma slips_simple (A : Arena) (v : Voyage τ β k R (l.starts b τ)) :
    Simple (slips A v) :=
  simple_knot v (fun n => A.read (l.read b n) 1)

public def TapeMark.duty (C : ℝ) (toll : ℝ → ℝ) (d : ℝ) : ℝ :=
  toll (max 1 d) + (2 * (4*C + 1) + (max 1 d)^2 + (Therm.unit.width^2 + 10*C))

public lemma TapeMark.forecast [Arena.Facts] [ArithmeticCorrectionLaws] [Edge.{1}] [MeasurableDiskLaws]
    (L1 : 1 ≤ L) (dvd : P ∣ l.N) (g : RadixGauge L k P)
    (v : Voyage τ β k R (l.starts b τ)) {C} {z} (a : Score P v z C)
    (A : Arena) :
    dist (receipt A v) (A.read (l.coarse P) 1) ≤ √(Real.log k) + addOn L C ∧
    ∀ [A.Fold] (m : Meter A) toll, m.Laws k toll →
      ∀ d, m.Quiet 1 (receipt A v) z d (duty C toll d) := by
  have cash := stamp (fun s => A.read s 1) (show (0 : ℝ) < 1 by norm_num)
    (fun h => by rw [div_one, A.dist_read_of_refines h zero_le_one]; ring)
    L1 v g dvd a
  simp only [one_mul] at cash
  have d := Budget.of_integral a.int a.mean
  constructor
  · obtain ⟨i, le⟩ := center_dist (slips_simple A v) (A.read (l.coarse P) 1)
    have bc : Budget (fun ζ => addOn L (a.d ζ)) (addOn L C) :=
      (Budget.const _).add (d.mul (by norm_num))
    exact le.trans ((((Budget.const _).add bc).mono (fun ζ => (cash ζ).2.2)).le i)
  · intro _ m toll laws x Q _ w sw bw
    have same : slips A v = fun ζ =>
        reread A Therm.unit.l Therm.unit.u (l.read b (v.knot ζ)) := by
      funext ζ
      change _ = reread A 0 1 _
      rw [reread, shift_zero, sub_zero]
      rfl
    have mc : Budget (fun ζ => moment (a.a ζ)) (4*C) :=
      (d.mul (by norm_num : (0 : ℝ) ≤ 4)).mono fun ζ => (cash ζ).1
    have one : 1 ≤ max 1 x := le_max_left ..
    rw [receipt, same, ← a.center]
    exact laws.tell (t := .unit) g.large one (show _ ≤ 0 by linarith)
      one (same ▸ slips_simple A v) a.trace a.holo mc (c := fun ζ => 10 * a.d ζ)
      (fun ζ => (cash ζ).2.1.imp fun _ => And.right)
      (d.mul (by norm_num)) sw (fun q => (bw q).trans (le_max_right ..))

open MeasureTheory in
public lemma TapeMark.paid (v : Voyage τ β k R (l.starts b τ)) {C}
    {z} (a : Score P v z C) :
    let h := fun ζ => (unif _).CE (l.coarse P) (l.read b (v.knot ζ))
    Integrable h OAI.Analysis.Harmonic.circleMeasure ∧
    (∀ ζ, 0 ≤ h ζ) ∧
    (∫ ζ, h ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ 10 * C := by
  intro h
  have le (ζ) : h ζ ≤ 10 * a.d ζ := by
    obtain ⟨one, j, _, retrieves, small,-⟩ := a.packet ζ
    have hp : Refines (fun s => (j s, l.read b (v.knot ζ) s)) (l.coarse P) :=
      fun s t h => (retrieves _ _ (Prod.mk.inj h).2 (Prod.mk.inj h).1).1
    exact ((unif _).CE_mono' hp.reads).trans (((unif _).CE_le_H ..).trans (feeSmall j one small))
  have hm := (simple_knot v (fun n => (unif _).CE (l.coarse P) (l.read b n))).meas
  have n (ζ) : 0 ≤ h ζ := Law.CE_nonneg ..
  have hd := a.int.const_mul 10
  have hi : Integrable h OAI.Analysis.Harmonic.circleMeasure := hd.mono' hm (.of_forall fun ζ => by
    rw [Real.norm_of_nonneg (n _)]
    exact le ζ)
  exact ⟨hi, n, (integral_mono hi hd le).trans ((integral_const_mul ..).trans_le
    (mul_le_mul_of_nonneg_left a.mean (by norm_num)))⟩

omit [Digit] in
public theorem Postmark.of_prerequisites [Arena.Facts] [ArithmeticCorrectionLaws] [UniformArithmeticCorrection] [Edge.{1}]
    [MeasurableDiskLaws] : Postmark where
  alphabet := by
    intro _ l i j hN hM
    refine ⟨(i+j)*2, ?_⟩
    rw [area, hN, hM, ← pow_add, ← pow_mul]
  lower := by
    intro _ l _ τ β b k R v A
    exact ⟨slips_simple A v,
      center_body (slips_simple A v) (isClosed_lower 0) (fun _ x _ y => ControlLaw.Lower_chord x y)
        lower_wCenter (fun _ => lower_read A _ zero_le_one)⟩
  scale := CuspComparison.scale
  rates K hK B hB L L1 := by
    obtain ⟨C, -, good⟩ := UniformArithmeticCorrection.ok K hK B hB L
    refine ⟨addOn L C, duty C, ?_⟩
    intro l k P dvd g
    filter_upwards [good l k g.large P dvd g.low] with R h
    intro τ hτ β hβ b v _ _ A
    obtain ⟨a⟩ := h τ hτ β hβ b v
    exact forecast L1 dvd g v (sheetMusic a) A

open MeasureTheory in
omit [Digit] in
public theorem Ledger.of_prerequisites [ArithmeticCorrectionLaws] [UniformArithmeticCorrection] : Ledger where
  uniform := ArithmeticCorrectionLaws.uniform_read
  ticket l _ b n P dvd := by
    dsimp only
    have f := fee (b := b) dvd n
    refine ⟨by linarith only [f], ?_⟩
    unfold Law.CE
    rw [Law.H_pair_comm]
    unfold shannon at f
    linarith only [f]
  cash K hK B hB L := by
    obtain ⟨C,-,g⟩ := UniformArithmeticCorrection.ok K hK B hB L
    refine ⟨10 * C, fun l k P dvd gauge => ?_⟩
    filter_upwards [g l k gauge.large P dvd gauge.low] with R g τ hτ β hβ b v
    intro _ _ h
    obtain ⟨a⟩ := g τ hτ β hβ b v
    exact paid v (sheetMusic a)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
