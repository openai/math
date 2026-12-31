module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drag
public import OAI.NumberTheory.Langlands.Numeric
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Gearing: from static rates to the clutch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Lab Peak

def orbit (d : ℕ) (z w : ℍ) : ℝ :=
  Price.brody d * ‖(w:ℂ) - z‖ / min z.im w.im

abbrev Dial.Spins (X : Dial) (d : ℕ) := X.Running (orbit d)

namespace Gear

def axis (d : ℕ) (K : Key) : ℝ :=
  8 * max (Price.brody d * (1+K.C)) (K.bound 1)

end Gear

open Gear

/-- Universal gear setting (doesn't need all key fields). -/
def gear (d : ℕ) (K : Key) : Meter :=
  ⟨K.γ⁻¹, axis d K ^ K.γ⁻¹⟩

variable {d : ℕ} {K : Key}

lemma axis_ge (d : ℕ) (ok : K.OK) : 8 ≤ axis d K :=
  (le_mul_of_one_le_right (by norm_num) ((ok.one_le 1).trans (le_max_right ..)))

lemma gear_ok (d : ℕ) (ok : K.OK) : (gear d K).OK :=
  ⟨(one_le_inv₀ ok.pos).mpr ok.le_one,
    Real.one_le_rpow (by linarith [axis_ge d ok]) (inv_nonneg.mpr ok.pos.le)⟩


variable {a b δ r : ℝ} {z : ℍ} {X : Dial} {s : Score}

/-- Error budget in both ordinary and fractional powers. -/
lemma gear_error (ok : K.OK) (h : (gear d K).Small z a b δ)
    {x : ℝ} (hx : 0 ≤ x) (le : x ≤ (a + |b|)/z.im) :
    axis d K * x ≤ δ ∧ axis d K * x ^ K.γ ≤ δ := by
  have he : 1 ≤ axis d K := by linarith [axis_ge d ok]
  have hd : 0 ≤ axis d K := zero_le_one.trans he
  have sc : (axis d K)^K.γ⁻¹ * x ≤ δ^K.γ⁻¹ := by
    refine (mul_le_mul_of_nonneg_left le (Real.rpow_nonneg hd K.γ⁻¹)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ z.im_pos, mul_comm _ z.im]
    exact h.scale
  constructor
  · calc axis d K * x
      _ ≤ axis d K ^ K.γ⁻¹ * x := by
        gcongr
        exact Real.self_le_rpow_of_one_le he (gear_ok d ok).1
      _ ≤ δ ^ K.γ⁻¹ := sc
      _ ≤ δ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge h.pos h.le
          (show 1 ≤ K.γ⁻¹ from (gear_ok d ok).1)
  · have H := Real.rpow_le_rpow (by positivity) sc ok.pos.le
    rwa [Real.mul_rpow (by positivity) hx,
      Real.rpow_inv_rpow hd ok.pos.ne', Real.rpow_inv_rpow h.pos.le ok.pos.ne'] at H


def origin (K : Key) (a b : ℝ) (z : ℍ) : ℍ :=
  ⟨K.source a b z, by simpa using z.im_pos⟩

lemma orbit_origin [Price.Brody] (ok : K.OK)
    (h : (gear d K).Small z a b δ) (ha : 0 ≤ a) :
    orbit d z (origin K a b z) ≤ δ/8 := by
  have hc := ok.C_pos
  have hz := z.im_pos
  have hn : ‖K.source a b z - z‖ ≤ (1+K.C) * (a+|b|) := by
    unfold Key.source
    rw [show (z:ℂ) - b + ↑(K.C*a) - z = ↑(K.C*a-b) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [le_abs_self b, abs_nonneg b],
      by nlinarith [neg_le_abs b, abs_nonneg b]⟩
  unfold orbit
  rw [show (origin K a b z).im = z.im from K.im_source a b z, min_self, le_div_iff₀ (by norm_num)]
  have hd := (Price.Brody.bound d).one_le
  calc _
    _ ≤ Price.brody d * ((1+K.C)*(a+|b|)) / z.im * 8 := by
        gcongr
        exact hn
    _ = 8 * (Price.brody d * (1+K.C)) * ((a+|b|)/z.im) := by ring
    _ ≤ axis d K * ((a+|b|)/z.im) := by
      unfold axis
      gcongr
      exact le_max_left ..
    _ ≤ δ := (gear_error ok h (by positivity) le_rfl).1



private lemma cost {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1+x/8) * Real.exp (x/8) ≤ 1+x := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)) (by positivity))
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

variable [Price.Brody]

theorem gear_drift (ok : K.OK) (ha : 0 ≤ a)
    (spin : X.Spins d) (hr : 0 < r)
    (h : (gear d K).Small z a b δ)
    {inp : ℂ → Fare} {D : TriCat.{0}} {Q : Price D}
    {v : X.C.Obj} {w : D}
    (hin : inp (K.source a b z) = (X.price (origin K a b z)).fare v)
    (rate : s.Rates K inp a b z (r • Q.fare w)) :
    Drift (X.price z) Q r δ v w := by
  have dp := h.pos
  have hz := z.im_pos
  let P := X.price z
  let R := X.price (origin K a b z)
  have close : P.Close R (δ/8) :=
    (spin z _).mono (orbit_origin ok h ha)
  obtain ⟨hx, hy⟩ := gear_error ok h (x := a/z.im) (by positivity)
    (by gcongr; linarith [abs_nonneg b])

  have cut (x) (n : 0 ≤ x) (hx : axis d K * x ≤ δ) :
      K.bound 1 * x ≤ δ/8 := by
    rw [le_div_iff₀ (by norm_num), mul_comm _ 8, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) n).trans hx
  have m := cut _ (by positivity) hx
  have n := cut _ (by positivity) hy
  have l : a / z.im ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) (ok.one_le 1)).trans
      (m.trans (by linarith [h.le]))
  constructor
  · intro p hp
    have ge : R.Ge (p-δ) v := (close.disp.mono (by linarith)).ge hp
    simpa only [Fare.smul_ge _ _ hr, Price.fare_ge] using
      rate.ge (p-δ) (by rw [hin, Price.fare_ge]; exact ge)
  · intro p hp
    have low := rate.low 1 l (p+δ/8) (by rw [hin, Price.fare_low]; exact close.disp.low hp)
    rw [Fare.smul_low _ _ hr, Price.fare_low] at low
    exact Q.low_mono low (by change p+δ/8 + K.bound 1 * (a/z.im)^K.γ ≤ _; linarith)
  · have ma := rate.mass 1 l
    rw [hin] at ma
    have save := cost h.pos.le h.le
    have rm := R.mass_nonneg v
    calc _
      _ ≤ (1+δ/8)*R.mass v := ma.trans (mul_le_mul_of_nonneg_right (by gcongr; exact n) rm)
      _ ≤ (1+δ/8)*(Real.exp (δ/8)*P.mass v) := by gcongr; exact close.mass _
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right save (P.mass_nonneg v)
  · have ch := rate.charge 1 l
    rw [hin] at ch
    have save := cost h.pos.le h.le
    calc _
      _ ≤ ‖↑r * Q.Z w - R.Z v‖ + ‖R.Z v - P.Z v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ/8*(Real.exp (δ/8)*P.mass v) + (Real.exp (δ/8)-1)*P.mass v :=
        add_le_add (ch.trans <| mul_le_mul m (close.mass v) (R.mass_nonneg v)
          (by positivity)) (close.error v)
      _ ≤ _ := by
        rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (P.mass_nonneg v)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
