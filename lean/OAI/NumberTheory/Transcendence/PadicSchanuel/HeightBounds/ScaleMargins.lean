module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking

/-!
# Margins for scalar height estimates

Compare interpolation decay and polynomial coefficient growth with the available height
margin at the chosen scale.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScaleMargins
open Calibration Filter Real

public structure Margins (n : ℕ) (k a S T W : ℝ) (arc : Bool) (γ : ℝ) : Prop where
  Slo : 1 ≤ S
  Shi : S ≤ k
  Tlo : 1 ≤ T
  Thi : T ≤ k
  pay : cap k a * γ ≤ 1/2
  arcDeep : arc = true → 10 ≤ γ * T
  charge : ∀ m : ThetaLimit n →₀ ℕ, Fits arc k a m → 0 < m .u → ∀ q,
    (∑ r, k ^ premium a r * m r) + W + m q ≤ γ * S * m .u

variable {I : Type} (C : GrowthScale I)

public lemma premium_le (i : I) {n : ℕ} (q : ThetaLimit n) :
    C.k i ^ premium C.a q ≤ C.k i := by
  apply (C.kpow_mono i (e := 1) _).trans (rpow_one _).le
  cases q <;> simp only [premium] <;> linarith [C.a_pos, C.a_lt]

private def freq (arc : Bool) (a : ℝ) : ℝ :=
  if arc then 1 - a/3 else 28*a

private lemma mix (i : I) (arc : Bool) {n : ℕ} (q : ThetaLimit n) :
    C.k i ^ premium C.a q * band arc (C.k i) C.a q ≤ C.k i ^ freq arc C.a := by
  rw [band]
  split_ifs with hc he hj
  · subst q
    subst arc
    rw [premium, ← rpow_add (C.k_pos i)]
    exact C.kpow_mono i (by simp only [freq, ↓reduceIte]; linarith [C.a_pos])
  · rw [mul_zero]
    exact (C.kpow_pos ..).le
  · have bp : premium C.a q ≤ 8 * C.a := by
      cases q with
      | c => contradiction
      | _ => simp only [premium]; linarith [C.a_pos]
    rw [← rpow_add (C.k_pos i)]
    apply C.kpow_mono
    unfold freq
    split <;> linarith [C.a_lt]
  · have : premium C.a q = 0 := by
      have : q ≠ .j := fun h => hj (Or.inl h)
      cases q <;> first | rfl | contradiction
    have ha : arc = true := Bool.eq_true_of_not_eq_false (fun h => hj (Or.inr h))
    simp [this, ha, freq]

private lemma ratio (i : I) {n : ℕ} {arc : Bool}
    (m : ThetaLimit n →₀ ℕ) (fits : Fits arc (C.k i) C.a m)
    (q : ThetaLimit n) :
    (∑ r, C.k i ^ premium C.a r * m r) + (m q : ℝ) ≤
      (Fintype.card (ThetaLimit n) + 1) * C.k i ^ freq arc C.a * m .u := by
  have price r : C.k i ^ premium C.a r * m r ≤ C.k i ^ freq arc C.a * m .u := by
    apply (mul_le_mul_of_nonneg_left (fits r) (C.kpow_pos ..).le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mix ..) (Nat.cast_nonneg _)
  have p : 1 ≤ C.k i ^ premium C.a q := one_le_rpow (C.one_lt_k _).le (by
    cases q <;> simp only [premium] <;> linarith [C.a_pos, C.a_lt])
  rw [mul_assoc, add_mul, one_mul]
  exact add_le_add (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => price r))
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) p).trans (price q))

public lemma gap {s : ℝ} (hs : s ∈ C.interval) (n : ℕ) (W : ℝ) (hw : 0 ≤ W)
    (T : ℝ) (ht : 0 < T) (arc : Bool) :
    ∀ᶠ i in C.U,
      Margins n (C.k i) C.a (C.k i ^ s) (T * C.k i ^ C.a) W arc
        (C.k i ^ (if arc then -C.a/1000 else -1 + 60*C.a)) := by
  let e := if arc then -C.a/1000 else -1 + 60*C.a
  let f := freq arc C.a
  let c : ℝ := Fintype.card (ThetaLimit n) + 1
  have hs' : 1 - C.a/4 ≤ s := hs.1
  have hs'' : s ≤ 1 - C.a/8 := hs.2
  have ap := C.a_pos
  have al := C.a_lt
  have fp : 0 ≤ f := by unfold f freq; split <;> linarith
  have fe : f < e + s := by unfold f e freq; split <;> linarith
  have te : C.HasPowerOrder (fun i => T * C.k i ^ C.a) C.a := by
    simpa using ((C.hasPowerOrder_const ht).mul (C.rpow_hasPowerOrder C.a))
  filter_upwards [
    (C.rate_const 1 le_rfl).vs te.hi ap,
    te.rate.vs C.height_hasPowerOrder.hi (by linarith),
    ((C.kpow_rate (C.a/10000)).mul (C.kpow_rate e)).vs
      (C.hasPowerOrder_const (by norm_num : (0:ℝ) < 1/2)).hi (by unfold e; split <;> linarith),
    (C.rate_const 10 le_rfl).vs ((C.rpow_powerLowerBound (-C.a/1000)).mul te.hi) (by linarith),
    (((C.kpow_rate f).const_mul c).add_const W fp).vs ((C.rpow_powerLowerBound e).mul (C.rpow_powerLowerBound s)) fe]
    with i hT ht' hp ha hb
  exact ⟨one_le_rpow (C.one_lt_k _).le (by linarith),
    (C.kpow_mono i (by linarith)).trans (rpow_one _).le,
    hT.le, ht'.le, hp.le, fun h => by rw [ite_eq_left h]; exact ha.le,
    fun m fits pos q => by
      apply le_trans _ (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))
      rw [add_right_comm, add_mul]
      exact add_le_add (ratio C i m fits q)
        (le_mul_of_one_le_right hw (by exact_mod_cast pos))⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScaleMargins
