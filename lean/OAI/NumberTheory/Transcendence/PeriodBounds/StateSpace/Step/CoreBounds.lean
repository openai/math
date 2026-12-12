module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.CoreBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength

/-!
# Length increment and bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Bounds

variable [CoreFacts]
variable [Digit] {ι : Type} [Finite ι] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma length_of_reps {x : StateSpace A t ι} (h : x.Localized)
      (f : (n : ℕ) → A (box ι n)) (b : Bond) (d : ∀ᶠ n in atTop,
        dist x.val (AmbientSpace.embed t (f n)) ≤ b.fee n) :
    Tendsto (fun n => (radial n).len t (f n)) atTop (𝓝 x.length) := by
  exact tendsto_length_of_approx h b d

lemma both_tails {x : StateSpace A t ι} {a : Bond} {S : ℝ} (h : x.Close a S) :
    ∃ j : ℕ, (j:ℝ) ≤ (a.delay + 1) * max 1 S ∧
      x.Tails a .low (-(j:ℤ)) ∧ x.Tails a .high j := by
  exact ⟨⌈(a.delay:ℝ) * max 1 S⌉₊,
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [le_max_left (1:ℝ) S]),
    close_tails h (Nat.le_ceil _)⟩

variable [AmbientSpace.AmbientFacts]

lemma increment {x : StateSpace A t ι} {a : Bond} {S : ℝ} (h : x.Close a S)
      {n} (hn : a.Ready S n) :
    let f := DigitBand.grow t (radial_mono (Nat.le_succ n)) (x.rho n)
    (radial (n+1)).len t f = (radial n).len t (x.rho n) ∧
    |A.length f - A.length (x.rho (n+1))| ≤
      (√(2 * Nat.card ι * Real.log Digit.val) * 4) * √(n+1 : ℝ) * a.fee n := by
  intro f
  constructor
  · rw [← AmbientSpace.length_embed (DigitBand.radial_zero _).1 (DigitBand.radial_zero _).2,
      ← AmbientSpace.length_embed (DigitBand.radial_zero _).1 (DigitBand.radial_zero _).2]
    exact congrArg _ (AmbientSpace.embed_grow ..)
  have d₁ : dist x.val (AmbientSpace.embed t f) ≤ 2 * a.fee n := by
    unfold f
    rw [AmbientSpace.embed_grow]
    exact close_dist h hn le_rfl
  have d₂ := close_dist h hn (radial_mono (ι:=ι) (Nat.le_succ n))
  have d := (dist_triangle_left ..).trans (add_le_add d₁ d₂)
  rw [AmbientSpace.dist_embed] at d
  rw [← Real.dist_eq]
  refine (A.lipschitz_length _ |>.dist_le_mul ..).trans ?_
  refine (mul_le_mul_of_nonneg_left d (Real.sqrt_nonneg _)).trans ?_
  rw [width_radial]
  push_cast
  rw [show Nat.card ι * (2 * (n + 1:ℝ)) * Real.log Digit.val =
      (n+1:ℝ)*(2 * Nat.card ι * Real.log Digit.val) by ring,
    Real.sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

omit [AmbientSpace.AmbientFacts] in

lemma uniform_continuity (a : Bond) (S : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {x y : StateSpace A t ι},
      x.Close a S → y.Close a S → dist x y < δ → |x.length - y.length| < ε := by
  obtain ⟨b,g⟩ := length_rate (ι := ι) a a
  intro ε he
  obtain ⟨n,h,p⟩ := ((b.ready_eventually S).and (b.tendsto_fee.eventually_lt_const (by
    positivity : (0:ℝ) < ε/3))).exists
  let w := √(width (box ι n))
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  refine ⟨ε/3/(w+1), by positivity, fun {A} _ _ {t x y} hx hy d => ?_⟩
  have cmp : |(radial n).len t (x.rho n) - (radial n).len t (y.rho n)| < ε/3 := by
    rw [DigitBand.len, DigitBand.len, sub_sub_sub_cancel_right, ← Real.dist_eq]
    refine ((A.lipschitz_length _).dist_le_mul ..).trans_lt ?_
    exact (mul_le_mul
      (le_add_of_nonneg_right (a := w) zero_le_one)
      ((lipschitz_restrict _).dist_le_mul x y |>.trans (by simp))
      dist_nonneg (show 0 ≤ w+1 by positivity)).trans_lt
      ((lt_div_iff₀' (by positivity)).mp d)
  have cmp' {x : StateSpace A t ι} (k : x.Close a S) :
      |(radial n).len t (x.rho n) - x.length| < ε/3 :=
    ((g k h le_rfl (radial_mono (by omega))).1).trans_lt p
  apply abs_lt.mpr
  constructor <;> linarith [abs_lt.mp cmp, abs_lt.mp (cmp' hx), abs_lt.mp (cmp' hy)]

end Bounds

theorem CoreBoundFacts.of_prerequisites [CoreFacts] [AmbientSpace.AmbientFacts] : CoreBoundFacts where
  increment := Bounds.increment
  length_of_reps := Bounds.length_of_reps
  uniform_continuity := Bounds.uniform_continuity
  both_tails := Bounds.both_tails

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
