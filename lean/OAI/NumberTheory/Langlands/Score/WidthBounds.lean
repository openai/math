module

public import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.ScoreCAT
import Mathlib.Tactic.Linarith

/-!
# Width estimates (P1 `measurements:lem:width`)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

theorem abs_npair_sub_le {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G H : Score L} (hF : F.L2) (hG : G.L2) (hH : H.L2) :
    |F.npair H - G.npair H| ≤ F.nd2 G * H.nd2 0 := by
  unfold npair nd2
  rw [← sub_div, abs_div, abs_of_nonneg (rk_nonneg _), div_mul_div_comm,
    Real.mul_self_sqrt (rk_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (rk_nonneg _)
  have h := abs_pairing_sub_le (X := Score2 L) ⟨F, hF⟩ ⟨G, hG⟩ ⟨H, hH⟩
  rw [Score2.pairing_eq, Score2.pairing_eq] at h
  exact h

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {I : Type*} {X : I → C}

section
variable [Finite I] (F : Score (Sb (bipro X)))

@[simp] theorem width_neg (x : I → ℝ) : F.width (-x) = F.width x := by
  unfold width
  rw [neg_neg]
  ring

@[simp] theorem zero_width (X : I → C) (x : I → ℝ) :
    (0 : Score (Sb (bipro X))).width x = 0 := by simp [width, npair]

theorem scale_width (x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (F.scale a).width x = a * F.width x := by
  unfold width
  rw [scale_npair _ _ ha, scale_npair _ _ ha]
  ring

variable (X)

@[simp] theorem charge_const (a : ℝ) : charge X (fun _ => a) = constant a := direct_constant ..

@[simp] theorem charge_zero : charge X 0 = 0 := charge_const X 0

theorem charge_smul (x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    charge X (a • x) = (charge X x).scale a := by
  rw [charge, charge, ← direct_scale]
  congr 1
  funext i
  let d := (constant 0 : Score (Sb (X i))).grid
  exact (d.realizes_constant (a * x i)).eq_of
    ((d.realizes_constant (x i)).scale ha) (fun _ => rfl)

variable {X}

@[simp] theorem width_const (a : ℝ) : F.width (fun _ => a) = 0 := by
  unfold width npair
  rw [charge_const, show -(fun _ : I => a) = fun _ => -a from rfl,
    charge_const, pair_constant, pair_constant]
  ring

@[simp] theorem width_zero : F.width 0 = 0 := F.width_const 0

theorem width_smul (a : ℝ) (x : I → ℝ) : F.width (a • x) = |a| * F.width x := by
  have aux (b : ℝ) (hb : 0 ≤ b) : F.width (b • x) = b * F.width x := by
    unfold width
    rw [← smul_neg, charge_smul _ _ hb, charge_smul _ _ hb,
      npair_scale _ _ hb, npair_scale _ _ hb]
    ring
  rcases le_total 0 a with h|h
  · simpa [abs_of_nonneg h] using aux a h
  · simpa [abs_of_nonpos h] using aux (-a) (neg_nonneg.mpr h)

variable {F}

theorem width_nonneg (hF : F.L2) (x : I → ℝ) : 0 ≤ F.width x := by
  let := Fintype.ofFinite I
  obtain ⟨o, _⟩ := exists_antitone_order x
  simpa using le_width hF o o x

theorem width_add_le (hF : F.L2) (x y : I → ℝ) :
    F.width (x + y) ≤ F.width x + F.width y := by
  let := Fintype.ofFinite I
  obtain ⟨o, p, h⟩ := exists_width_eq (X := X) (x + y)
  rw [h F hF]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (le_width hF ..) (le_width hF ..)

theorem width_abs_sub_le (hF : F.L2) (x y : I → ℝ) :
    |F.width x - F.width y| ≤ F.width (x - y) := by
  have a := width_add_le hF (x - y) y
  have b := width_add_le hF (y - x) x
  rw [sub_add_cancel] at a b
  rw [← neg_sub, width_neg] at b
  rw [abs_le]
  constructor <;> linarith

theorem width_add_const (hF : F.L2) (x : I → ℝ) (a : ℝ) :
    F.width (fun i => x i + a) = F.width x := by
  have h := width_abs_sub_le hF (x + fun _ => a) x
  rw [add_sub_cancel_left, width_const, abs_nonpos_iff, sub_eq_zero] at h
  exact h

end

/-- Sector-weighted RMS. -/
def chargeRms [Finite I] (X : I → C) (x : I → ℝ) : ℝ :=
  (charge X x).nd2 0

theorem chargeRms_nonneg [Finite I] (X : I → C) (x : I → ℝ) : 0 ≤ chargeRms X x :=
  nd2_nonneg ..

section
variable [Fintype I] (X)

theorem direct_npair_charge {G : ∀ i, Score (Sb (X i))} (hG : ∀ i, (G i).L2)
    (x : I → ℝ) :
    (direct G).npair (charge X x) = (∑ i, (G i).mean * x i) / len C (bipro X) := by
  rw [npair, charge, pair_direct hG (fun _ => (bounded_constant _).l2)]
  simp

theorem charge_npair_charge (x y : I → ℝ) : (charge X x).npair (charge X y) =
    (∑ i, len C (X i) * (x i * y i)) / len C (bipro X) := by
  rw [charge, direct_npair_charge X (fun _ => (bounded_constant _).l2)]
  simp [mul_assoc]

theorem chargeRms_sq (x : I → ℝ) : (chargeRms X x)^2 =
    (∑ i, len C (X i) * (x i)^2) / len C (bipro X) := by
  rw [chargeRms, nd2_zero_sq, charge_npair_charge]
  simp_rw [sq]

variable {X}

theorem abs_sub_sum_mul_support_le {F G : Score (Sb (bipro X))}
    (hF : F.L1) (hG : G.L1) (o : LinearOrder I) {x : I → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    |(∑ i, x i * F.support o i) - ∑ i, x i * G.support o i| ≤ R * F.nd1 G := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_support_sub_le hF hG o) hR))
  simp_rw [abs_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

end

variable [Finite I]

theorem direct_width {G : ∀ i, Score (Sb (X i))} (hG : ∀ i, (G i).L2) (x : I → ℝ) :
    (direct G).width x = 0 := by
  let := Fintype.ofFinite I
  simp [width, direct_npair_charge X hG, neg_div]

@[simp] theorem chargeRms_neg (X : I → C) (x : I → ℝ) :
    chargeRms X (-x) = chargeRms X x := by
  let := Fintype.ofFinite I
  apply (sq_eq_sq₀ (chargeRms_nonneg ..) (chargeRms_nonneg ..)).mp
  simp [chargeRms_sq]

variable {F G : Score (Sb (bipro X))}

theorem abs_width_sub_le_d1 (hF : F.L2) (hG : G.L2) {x : I → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    |F.width x - G.width x| ≤ 2 * R * F.nd1 G := by
  let := Fintype.ofFinite I
  obtain ⟨o, p, h⟩ := exists_width_eq (X := X) x
  rw [h F hF, h G hG, abs_le]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have z t := abs_le.mp (abs_sub_sum_mul_support_le hF.l1 hG.l1 t hR hx)
  constructor <;> linarith only [z o, z p]

theorem abs_width_sub_le (hF : F.L2) (hG : G.L2) (x : I → ℝ) :
    |F.width x - G.width x| ≤ 2 * chargeRms X x * F.nd2 G := by
  have z y := abs_le.mp (abs_npair_sub_le hF hG (l2_charge X y))
  simp only [← chargeRms.eq_def] at z
  have zx := z (-x)
  rw [chargeRms_neg] at zx
  rw [width, width, abs_le]
  constructor <;> linarith only [zx, z x]

theorem width_le (hF : F.L2) (x : I → ℝ) :
    F.width x ≤ 2 * chargeRms X x * F.nd2 0 := by
  have h := abs_width_sub_le hF (bounded_constant 0).l2 x
  change |F.width x - (0 : Score (Sb (bipro X))).width x| ≤ _ at h
  rw [zero_width, sub_zero] at h
  exact le_trans (le_abs_self _) h

end OAI.NumberTheory.Langlands.Score
