module

public import OAI.NumberTheory.Langlands.Price.PostageDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.BandCost
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-! A tilt reads postage with error bounded by a local rank. -/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}} {P Q : Price C} {W : C → ℂ} {k : ℝ} {t : ℂ}

public lemma postage_high (h : IsCharge W) {p : ℝ} {X : C} (hx : P.High (p+1/8) X) :
    P.postage W p X = W X := by
  rw [postage, P.bandHigh_high h (by linarith) hx, add_sub_cancel_left, Complex.real_smul]
  push_cast
  ring

public lemma postage_low (h : IsCharge W) {p : ℝ} {X : C} (hx : P.Low p X) :
    P.postage W p X = 0 := by
  rw [postage, P.bandHigh_low h (by linarith) hx, mul_zero]

lemma postage_split (h : P.Capped W k) (p : ℝ) {q : ℝ} {A X B : C} (c : P.IsCut q A X B) :
    P.postage W p X = P.postage W p A + P.postage W p B := by
  simp only [postage, bandHigh_eq]
  rw [← mul_add, ← intervalIntegral.integral_add (h.int A) (h.int B)]
  congr 1
  exact intervalIntegral.integral_congr (fun u _ => h.charge (c.map_upper u).ext)

lemma postage_bound (h : P.Capped W k) (p : ℝ) (X : C) :
    ‖P.postage W p X‖ ≤ k * P.mass X := by
  have l := h.bandHigh_le p (p+1/8) X
  rw [add_sub_cancel_left, abs_of_pos (by norm_num : (0:ℝ) < 1/8)] at l
  rw [postage, norm_mul, Complex.norm_ofNat]
  linarith

lemma tilt [Deformation] (pc : P.Complete) (h : P.Capped W k) (ht : ‖t‖ * k ≤ 1/4) :
    ∃ Q : Price C, (∀ X, Q.Z X = P.Z X + t * W X) ∧
      P.Disp Q (1/8) ∧ ∀ X, Q.mass X ≤ 2 * P.mass X := by
  let V (X : C) := P.Z X + t * W X
  have v : IsCharge V := by
    intro A X B c
    unfold V
    rw [P.add c, h.charge c]; ring
  have e : P.Error V (1/4) := by
    intro X
    unfold V
    rw [add_sub_cancel_left, norm_mul]
    refine (mul_le_mul_of_nonneg_left (h.bound X) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (P.mass_nonneg _)
  obtain ⟨Q, -, z, d⟩ := Deformation.exists_price P V _ pc v (by norm_num) (by norm_num) e
  rw [← z] at e
  have d₀ : P.Disp Q (1/8) :=
    d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num))
  refine ⟨Q, congrFun z, d₀, ?_⟩
  have d₁ := d₀.mono (by norm_num : (1:ℝ)/8 ≤ 1)
  have e' : Q.Error P.Z (1/2) := by
    intro X
    rw [norm_sub_rev]
    refine (e X).trans ?_
    linarith [Deformation.mass_lower (by norm_num) d₁ e X, Q.mass_nonneg X]
  intro X
  linarith [Deformation.mass_lower (by norm_num) d₁.symm e' X]

lemma abs_D_le_mass (P : Price C) (p : ℝ) (X : C) : |P.D p X| ≤ P.mass X :=
  (P.abs_turnIm_le_mass p _).trans (P.mass_upper_le ..)

lemma tilt_center (h : P.Capped W k) (ht : ‖t‖ * k ≤ 1/4) (p : ℝ) {X : C}
    (m : Q.mass X ≤ 2 * P.mass X) (b : P.InBand (p-1/2) X) :
    |(Q.D p X - P.D p X) - turnIm p (t * P.postage W p X)| ≤ 13 * P.r (p-1/2) X := by
  have post : |turnIm p (t * P.postage W p X)| ≤ 1/4 * P.mass X := by
    refine (abs_turnIm_le _ _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (postage_bound h p X) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (P.mass_nonneg _)
  have d := abs_sub (Q.D p X) (P.D p X)
  refine (abs_sub _ _).trans ?_
  linarith [abs_D_le_mass P p X, abs_D_le_mass Q p X, b.mass]

/-- Single tilt approximates the effect of postage, uniformly in phase
and tested object. -/
public lemma post_tilt [Deformation] (pc : P.Complete) (h : P.Capped W k)
    (ht : ‖t‖ * k ≤ 1/4) :
    ∃ Q : Price C, P.MapBounded Q (𝟭 C) ∧ ∀ p X,
      |(Q.D p X - P.D p X) - turnIm p (t * P.postage W p X)| ≤ 13 * P.r (p-1/2) X := by
  obtain ⟨Q,z,d,m⟩ := tilt pc h ht
  refine ⟨Q, ⟨⟨_, d.sends⟩, ⟨2,m⟩⟩, ?_⟩
  intro p X
  let f Y := |(Q.D p Y - P.D p Y) - turnIm p (t * P.postage W p Y)|
  suffices lo : ∀ Y, P.Low (p+1/8) Y → f Y ≤ 13 * P.r (p-1/2) Y by
    have c := P.cut (p+1/8) X
    have hi := P.high_mono c.high (show p ≤ _ by linarith)
    have hi' := Q.high_mono (d.high c.high) (show p ≤ _ by linarith)
    have e : f X = f (P.lower (p+1/8) X) := by
      unfold f
      rw [postage_split h p c, postage_high h.charge c.high,
        P.D_add_high c.ext hi, Q.D_add_high c.ext hi', z, turnIm_add, mul_add, turnIm_add]
      congr 1
      ring
    change f X ≤ _
    rw [e, P.r_split _ c]
    refine (lo _ c.low).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact le_add_of_nonneg_left (P.r_nonneg _ _)
  intro Y hy
  have c := P.cut (p-1/8) Y
  have l := P.low_mono c.low (show _ ≤ p by linarith)
  have l' := Q.low_mono (d.low c.low) (show _ ≤ p by linarith)
  unfold f
  rw [postage_split h p c, postage_low h.charge l, add_zero,
    P.D_add_low c.ext l, Q.D_add_low c.ext l', P.r_split _ c]
  have b : P.InBand (p-1/2) (P.upper (p-1/8) Y) :=
    ⟨fun _ hq => P.high_mono c.high (by linarith), P.low_mono (c.low_A hy) (by linarith)⟩
  refine (tilt_center h ht p (m _) b).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact le_add_of_nonneg_right (P.r_nonneg _ _)

end OAI.NumberTheory.Langlands.Price
