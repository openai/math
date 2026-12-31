module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Expense
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reserve
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snow

/-!
# Fresh marker contribution in low winding

Markers normalized to second moment 1. Given winding reserve at
normalized scale, add a term from each label (pair against age).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open scoped ENNReal
open GaloisReciprocity.Winding

theorem rise_eq (b : Plate) (κ z : ℝ) :
    rise b κ z = fun t => b.a * sel κ z t := by
  funext t
  rw [rise, sel, min_comm, max_comm]

theorem rise_mono {b : Plate} (ok : b.OK) {κ : ℝ} (pos : 0 < κ)
    (z : ℝ) : Monotone (rise b κ z) := by
  intro u v h
  unfold rise
  gcongr
  exact ok.age.le

variable {G : Type} [Fintype G] [Nonempty G]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {b : Plate} (ok : b.OK) (m : rk (⊤ : L) = 1)

private theorem expense_rise {κ : ℝ} (hk : 0 < κ) (hl : κ ≤ 1)
    (X Y : Score2 L) (mx : X.pair X = 1) (my : Y.pair Y = 1)
    (y0 : Y.mean = 0) (mass : rk (⊤ : L) = 1) :
    Expense (4 * b.a) (fun z => -(X.toScore.map _ (rise_mono ok hk z)).pair Y.toScore) := by
  let f z := X.toScore.map _ (rise_mono ok hk z)
  have mf (z : ℝ) : Monotone (fun t => b.a * sel κ z t) := rise_eq b κ z ▸ rise_mono ok hk z
  intro t _
  have e := expense _ _ X.l2 Y.l2 y0 hk hl ok.age.le (-t) t f mf
    (fun z => by simp only [f, rise_eq])
  rw [mass, mx, my, show b.a * (1 + 1 + 2 * 1) = 4 * b.a by ring] at e
  exact e

variable {c B τ κ s l : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hτ : 0 < τ)
    (hk : 0 < κ) (hl : κ ≤ 1) (hs : 1 ≤ s) (le : s ≤ B)
    (hp : 0 < l) (lt : l ≤ 1)

def drift (X : G → Score2 L) (Y : Score2 L) (s τ l : ℝ)
    (d : ℝ → ℝ) (mono : Monotone d) : ℝ :=
  (τ * s) * (l / Nat.card G) * ∑ g, -((X g).toScore.map d mono).pair Y.toScore

include m hc hB hτ hl le hp lt

/-- Pay unnormalized reserve for wound cost `f`. -/
theorem reserve_drift {H : ℝ≥0∞} {h : ℝ → ℝ≥0∞} {f : ℝ → EReal}
    (X : G → Score2 L) (Y : Score2 L) (mx : ∀ g, (X g).pair (X g) = 1)
    (my : Y.pair Y = 1) (y0 : Y.mean = 0)
    (bound : IntegralBound
      (c * b.U * b.a^2 * l * ((1+κ/s)*Real.log (2/l) + 2/(κ/s))) H h)
    (price : ∀ z, f (s * z) ≤ h z +
      ↑(drift X Y s τ l (rise b (κ/s) z)
        (rise_mono ok (div_pos hk (zero_lt_one.trans_le hs)) z))) :
    Reserve H.toReal (snow b c B τ κ) f := by
  have hs' : 0 < s := by positivity
  have h1 : κ/s ≤ 1 := (div_le_one hs').mpr (hl.trans hs)
  have pieces := Expense.sum (fun g =>
    expense_rise ok (div_pos hk hs') h1 (X g) Y (mx g) my y0 m)
  have ex := pieces.scale (r := τ*s * (l / Nat.card G)) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at ex
  refine (reserve_of_winding bound ex hs' price).mono le_rfl ?_
  refine le_trans ?_ (snowDrift ok hc hB hτ hk hl hs le hp lt)
  apply mul_le_mul_of_nonneg_left _ hs'.le
  refine add_le_add le_rfl ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) ok.age.le) lt

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
