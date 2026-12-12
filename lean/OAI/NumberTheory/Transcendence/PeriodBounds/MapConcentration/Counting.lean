module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.ExponentialBound
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Counting at critical resolution

Two estimates used in finding exists_interpolable_rows that carry information:
* A color bound in the coefficient field (by compactness).
* An elementary entropy-increment principle.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open Finset
open Real (exp)

namespace Budget

variable {E : Type} [NormedField E]

/-- A coloring of the unit ball with classes of diameter ≤ B^(-5). -/
@[expose] public def Palette (B : Budget) (E : Type) [NormedField E] (D : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ B D ∧
    ∃ paint : E → I,
      ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → paint x = paint y → B.OK (-5) (x - y)

private theorem iter {q : E} (hq : 0 < ‖q‖) (hs : ‖q‖ ≤ exp (-1))
    {I : Type} [Fintype I] (paint : E → I) (center : I → E)
    (hp : ∀ x : E, ‖x‖ ≤ 1 → ‖x - center (paint x)‖ ≤ ‖q‖) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = Fintype.card I ^ n ∧
      ∃ p : E → J,
        ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → p x = p y → ‖x - y‖ ≤ 2 * exp (-n) := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, by simp, fun _ => (), fun x y hx hy _ => ?_⟩
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    linarith [norm_sub_le x y]
  | succ n ih =>
    obtain ⟨J, iJ, hc, p, hj⟩ := ih
    let u (x : E) := (x - center (paint x)) / q
    have hu x (hx : ‖x‖ ≤ 1) : ‖u x‖ ≤ 1 := by
      unfold u
      rw [norm_div, div_le_one hq]
      exact hp x hx
    refine ⟨I × J, inferInstance, by rw [Fintype.card_prod, hc, pow_succ'],
      fun x => (paint x, p (u x)), fun x y hx hy e => ?_⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    specialize hj _ _ (hu x hx) (hu y hy) e₂
    unfold u at hj
    rw [e₁, ← sub_div, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ hq] at hj
    rw [Nat.cast_succ, neg_add, Real.exp_add, ← mul_assoc]
    exact hj.trans (mul_le_mul_of_nonneg_left hs (by positivity))

public theorem palette (F : Type) [NontriviallyNormedField F] [ProperSpace F] :
    ∃ D : ℕ, ∀ B : Budget, B.Palette F D := by
  obtain ⟨q, hq, hs⟩ := NormedField.exists_norm_lt F (Real.exp_pos (-1))
  obtain ⟨t, _, ht, hc⟩ := (isCompact_closedBall (0 : F) 1).finite_cover_balls hq
  have cover (x : F) : ∃ i : t, ‖x‖ ≤ 1 → ‖x - (i : F)‖ ≤ ‖q‖ := by
    obtain hx | hx := le_or_gt ‖x‖ 1
    · obtain ⟨i, hi, e⟩ := Set.mem_iUnion₂.mp (hc (mem_closedBall_zero_iff.mpr hx))
      rw [Metric.mem_ball, dist_eq_norm] at e
      exact ⟨⟨i, hi⟩, fun _ => e.le⟩
    · obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hc (Metric.mem_closedBall_self zero_le_one))
      exact ⟨⟨i, hi⟩, fun h => (hx.not_ge h).elim⟩
  choose paint hp using cover
  let := ht.fintype
  refine ⟨7 * Fintype.card t, fun B => ?_⟩
  let n := ⌈6 * B.rate⌉₊
  have hn : 6 * B.rate ≤ n := Nat.le_ceil _
  have hb := B.large
  have hu : (n : ℝ) ≤ 7 * B.rate := by
    apply (Nat.ceil_lt_add_one (by linarith)).le.trans
    linarith
  obtain ⟨J, iJ, hJ, p, hj⟩ := iter hq hs.le paint Subtype.val hp n
  refine ⟨J, iJ, ?_, p, ?_⟩
  · rw [hJ, Nat.cast_pow]
    have h (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
    refine (pow_le_pow_left₀ (by positivity) (h _) n).trans ?_
    rw [← Real.exp_nat_mul, val]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [show 0 ≤ (Fintype.card t : ℝ) by positivity]
  · intro x y hx hy e
    apply (hj _ _ hx hy e).trans
    apply (mul_le_mul_of_nonneg_right B.two (by positivity)).trans
    rw [B.one, ← Real.exp_add, val]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith

end Budget

/-- If everything is indistinguishable at stage zero and distinguishable
at stage L then, inside a batch indistinguishable at some stage j,
many colors are needed for the very next stage. -/
public theorem increment {A : Type} [Fintype A] [Nonempty A]
    (P : ℕ → A → A → Prop) {L : ℕ} (hL : 0 < L)
    (h₀ : ∀ a b, P 0 a b) (h₁ : ∀ a b, P L a b → a = b) :
    ∃ j < L, ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (v : T → A),
      (∀ x y, P j (v x) (v y)) ∧
      ∀ (I : Type) (_ : Fintype I) (p : T → I),
        (∀ x y, p x = p y → P (j + 1) (v x) (v y)) →
          Fintype.card A ≤ Fintype.card I ^ L := by
  classical
  let big (j : ℕ) : Prop := ∃ (T : Type) (_ : Fintype T) (v : T → A),
    (∀ x y, P j (v x) (v y)) ∧ Function.Injective v ∧
      Fintype.card A ^ (L - j) ≤ Fintype.card T ^ L
  have : Nonempty {j : Fin L // big j} :=
    ⟨⟨⟨0, hL⟩, A, inferInstance, id, h₀, Function.injective_id, by simp⟩⟩
  obtain ⟨⟨⟨j, hj⟩, hb⟩, hmax⟩ := Finite.exists_max (fun j : {j : Fin L // big j} => j.1.val)
  have step (U : Type) [Fintype U] (w : U → A)
      (hw : ∀ x y, P (j + 1) (w x) (w y)) (inj : Function.Injective w) :
      Fintype.card U ^ L ≤ Fintype.card A ^ (L - (j + 1)) := by
    rcases (show j + 1 ≤ L from hj).eq_or_lt with e | e
    · rw [e] at hw ⊢
      have : Fintype.card U ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => inj (h₁ _ _ (hw x y))
      simpa using Nat.pow_le_pow_left this L
    · by_contra! h
      exact (Nat.lt_succ_self j).not_ge (hmax ⟨⟨j + 1, e⟩, U, inferInstance, w, hw, inj, h.le⟩)
  obtain ⟨T, iT, v, hv, hinj, hc⟩ := (show big j from hb)
  have ht : Nonempty T := by
    apply Fintype.card_pos_iff.mp
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, zero_pow hL.ne'] at hc
    exact (pow_pos Fintype.card_pos _).not_ge hc
  refine ⟨j, hj, T, iT, ht, v, hv, fun I iI p hp => ?_⟩
  have : Nonempty I := ht.map p
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => Fintype.card {x // p x = i})
  have h := step {x // p x = k} (v ∘ Subtype.val)
    (fun x y => hp _ _ (x.property.trans y.property.symm)) (hinj.comp Subtype.val_injective)
  have ht' : Fintype.card T ≤ Fintype.card I * Fintype.card {x // p x = k} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    exact (sum_le_sum (fun i _ => hk i)).trans_eq (by simp)
  rw [show L - j = L - (j + 1) + 1 by omega, pow_succ'] at hc
  have hle := hc.trans (Nat.pow_le_pow_left ht' L)
  rw [mul_pow] at hle
  exact le_of_mul_le_mul_right (hle.trans (Nat.mul_le_mul_left _ h)) (pow_pos Fintype.card_pos _)

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
