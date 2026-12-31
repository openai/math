module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle

/-!
# The spacing and phase estimates at a grid
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

namespace Grid

variable (G : Grid)

lemma label_cast (n : ℕ) : (G.label n : ℝ) = -((2 * (n : ℝ) + 1) * G.h) := by
  unfold label
  push_cast
  rfl

lemma gap_re (n : ℕ) : (G.gap n).re = 2 * (n : ℝ) * G.h := by
  cases n with
  | zero => simp; rfl
  | succ _ => push_cast; rfl

lemma gap_im (n : ℕ) : (G.gap n).im = 1 := by cases n <;> rfl

private lemma reaches : reach G.d (1/524288) ≤ G.h - 3 := by
  have : 1048576 * ((G.d : ℝ) + 1) ≤ G.h := by exact_mod_cast G.large
  unfold reach
  linarith

lemma left {m n : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ G.label n + 3) :
    G.d * (1 - angle (G.gap m) x) < 1 / 524288 := by
  apply complement_small (by norm_num)
  rw [gap_im, mul_one, gap_re]
  rw [label_cast] at hx
  have : (m : ℝ) * G.h ≤ (n : ℝ) * G.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  linarith only [this, G.reaches, hx]

lemma right {n : ℕ} {x : ℝ} (hx : (G.label n : ℝ) - 3 ≤ x) :
    G.d * angle (G.gap (n+1)) x < 1 / 524288 := by
  apply angle_small (by norm_num)
  rw [gap_im, mul_one, gap_re, Nat.cast_add, Nat.cast_one]
  rw [label_cast] at hx
  linarith only [G.reaches, hx]

end Grid

variable {X Y : RatSlot} {G : Grid} {m n : ℕ} {b : Table} {p : ℝ} {A : Y.Act}

/-- If all evaluations a little right of the label are high,
the gap price after the step nearly respects this bound. -/
lemma high_gap (h : Y.Boxes G.d b) (mn : m ≤ n)
    (evals : ∀ u : ℚ, G.label n + 1 ≤ u → u ≤ G.label n + 3 → Y.Q.High p ((Y.Γ u).obj A)) :
    (Y.P (G.gap m)).High (p - 1/262144) A := by
  let z := G.gap m
  let x := (G.label n : ℝ) + 2
  obtain ⟨s, hs, recov⟩ := h.recover_lower z x zero_lt_one (by norm_num : (0:ℝ) < 1/524288)
  have high u (hu : u ∈ s) : Y.Q.High p ((Y.Γ u).obj A) := by
    have h' := abs_lt.mp (hs u hu)
    unfold x at h'
    apply evals
    · exact_mod_cast show (G.label n : ℝ) + 1 ≤ u by linarith
    · exact_mod_cast show (u : ℝ) ≤ G.label n + 3 by linarith
  have key := recov A p le_rfl (fun u hu =>
    (Y.Q.mass_of_isZero (Y.Q.lower_zero (high u hu))).le)
  rw [mul_zero] at key
  have h0 := (Y.P z).mass_eq_zero_iff.mp (key.antisymm ((Y.P z).mass_nonneg _))
  apply (Y.P z).high_mono (((Y.P z).cut _ _).high_iff.mpr h0)
  have : G.d * (1 - angle z x) < 1/524288 :=
    G.left mn (by unfold x; linarith)
  linarith only [this]

/-- The same estimate for upper phase bounds, testing far right. -/
lemma low_of_evals {d : ℕ} (h : Y.Boxes d b) (z : ℍ) (y : ℝ)
    (evals : ∀ u : ℚ, y ≤ u → Y.Q.Low p ((Y.Γ u).obj A)) {q : ℝ} (hq : p < q) :
    (Y.P z).Low q A := by
  let δ := (q-p) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let x := max (y+1) (reach d δ * z.im - z.re)
  obtain ⟨s, hs, recov⟩ := h.recover_upper z x zero_lt_one hδ
  have low u (hu : u ∈ s) := evals u (by
    linarith only [(abs_lt.mp (hs u hu)).1, show y+1 ≤ x from le_max_left ..])
  have key := recov A p le_rfl (fun u hu =>
    (Y.Q.mass_of_isZero (Y.Q.upper_zero (low u hu))).le)
  rw [mul_zero] at key
  have h0 := (Y.P z).mass_eq_zero_iff.mp (key.antisymm ((Y.P z).mass_nonneg _))
  apply (Y.P z).low_mono (((Y.P z).cut _ _).low_iff.mpr h0)
  have : d * angle z x < δ :=
    angle_small hδ (sub_le_iff_le_add.mp (le_max_right ..))
  dsimp only [δ] at this ⊢
  linarith only [this]

lemma Seeded.gap {y : ℚ} {L : X.Coef ⥤ Y.Act} (seed : Seeded L y)
    (h : Y.Boxes G.d b) (hy : y ≤ G.label n + 1) (mn : m ≤ n) :
    X.Q.Sends (Y.P (G.gap m)) L (1/262144) where
  ge := by
    intro p A ha a hx
    rw [← add_sub_cancel_right a (1/262144)]
    apply high_gap h mn
    intro u hu _
    exact (seed.2 u (hy.trans hu)).ge ha (by linarith)
  low := by
    intro p A ha
    apply low_of_evals h _ (y : ℝ) (p := p) _ (by linarith)
    intro u hu
    simpa using (seed.2 u (by exact_mod_cast hu)).low ha

/-- Mapping cost for a low-phase tail. -/
lemma map_tail {C E : TriCat.{0}} {P : Price C} {Q : Price E} {F : C ⥤ E} {q e K : ℝ}
    (ex : TriCat.Exact F) (phase : ∀ U, P.High p U → Q.High q (F.obj U))
    (hk : 0 ≤ K) (cost : ∀ U, Q.mass (F.obj U) ≤ K * P.mass U)
    {V : C} (tail : P.mass (P.lower p V) ≤ e) :
    Q.mass (Q.lower q (F.obj V)) ≤ K * e := by
  have c := P.cut p V
  rw [Q.mass_lower_of_ext_high (c.ext.map ex) (phase _ c.high)]
  exact (Q.mass_lower_le ..).trans ((cost _).trans (mul_le_mul_of_nonneg_left tail hk))

/-- Evaluating a residual ahead; in particular we can use `p = -k - 1/2` here. -/
lemma OnTrack.eval {P : Port Y} {k e h} (t : OnTrack G P (n+1) k e h A)
    {r : Rates} (b : Y.Budget G.d r)
    {u : ℚ} {R : ℝ} (hu : (G.label n : ℝ) - 3 ≤ u) (hr : |(u : ℝ)| ≤ R)
    (hp : p ≤ -k - 1/512) :
    Y.Q.mass (Y.Q.lower p ((Y.Γ u).obj A)) ≤ r.eval (G.gap (n+1)) R * e := by
  refine map_tail (b.exact u) ?_ (r.eval_pos ..).le (b.eval _ hr) t.gap_tail
  intro U hU
  refine b.eval_ge u ((Y.P _).high_ge hU) ?_
  unfold cutoff
  linarith only [hp, G.right hu]

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
