module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.Spray

/-!
# Quantitative bounds for spraying

Exponential decay in `√s` per packet row up to polynomial and norm factors.
There are two bounds needed:

* recoded messages: clipped error in blur units
* temperature direction covariance: despite the recoding the
  *real linear* shear itself is near-identity in blur units.

Both estimates compare the preselected gate with a slightly perturbed shear.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer


open Matrix Real Speed
open Compression (V)
open scoped Matrix.Norms.Operator BigOperators

variable {ρ ι : Type} (S : Sprayer ρ ι)

private lemma dyad_mono : Monotone dyad := by
  unfold dyad
  intro a b h
  have : 0 < log 2 := log_pos (by norm_num)
  dsimp
  gcongr; norm_num

private lemma resolution_mono {s : ℝ} (hs : 1 ≤ s) : Monotone (Ink.resolution s) := by
  apply monotone_nat_of_le_succ
  rintro (_|_|_)
  · exact dyad_mono (le_add_of_nonneg_right (sqrt_nonneg _))
  · apply dyad_mono
    nlinarith [sq_sqrt (show 0 ≤ s by linarith)]
  · exact le_rfl

/-- Gain bound between different levels. -/
def fall := 2 * exp (-√S.s)

/-- Loss bound for passing from width to blur units. -/
def zoom := 2 * exp (9*S.s)

lemma fall_pos : 0 < S.fall := by unfold fall; positivity

lemma zoom_pos : 0 < S.zoom := by unfold zoom; positivity

positivity_by fall _ using fall_pos
positivity_by zoom _ using zoom_pos

lemma width_pos (i) : 0 < S.width i := Ink.width_pos ..
lemma blur_pos (i) : 0 < S.blur i := Ink.blur_pos ..

positivity_by width _ _ using width_pos
positivity_by blur _ _ using blur_pos

lemma width_le {i j} (hij : S.level j < S.level i) :
    S.width j ≤ S.width i * S.fall := by
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), fall,
    log_mul (by positivity) (by positivity), log_exp]
  have h : (S.level j : ℝ) + 1 ≤ S.level i := by exact_mod_cast hij
  unfold width Ink.width
  apply (log_dyad_le _).trans
  linarith [mul_le_mul_of_nonneg_right h (sqrt_nonneg S.s),
    lt_log_dyad (S.s + S.level i * √S.s)]

lemma blur_le (hs : 1 ≤ S.s) {i j} (hij : S.level j < S.level i) :
    S.blur j ≤ S.blur i * S.fall := by
  unfold blur Ink.blur
  rw [mul_assoc]
  exact mul_le_mul (resolution_mono hs hij.le) (S.width_le hij)
    (by positivity) (by positivity)

lemma width_div (hs : 1 ≤ S.s) (i) : S.width i / S.blur i ≤ S.zoom := by
  have h : 1 ≤ S.zoom * Ink.resolution S.s (S.level i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (resolution_mono hs (Nat.zero_le _))
      S.zoom_pos.le)
    rw [← log_le_log_iff (by positivity) (by positivity), log_one,
      log_mul (by positivity) (by positivity), zoom,
      log_mul (by positivity) (by positivity), log_exp, Ink.resolution]
    linarith [lt_log_dyad (-9*S.s)]
  rw [div_le_iff₀ (by positivity), blur, Ink.blur, ← mul_assoc]
  exact le_mul_of_one_le_left (S.width_pos _).le h

variable [Fintype ι]

lemma C_pos : 0 < S.C := (S.t.width _).C_pos

positivity_by C _ using C_pos

/-- Pointwise cutoff in width units. -/
def bulge := S.C * (100*S.s)^2

lemma bulge_nonneg : 0 ≤ S.bulge := by unfold bulge; positivity

positivity_by bulge _ using bulge_nonneg

lemma points_bound (hs : 1 ≤ S.s) (x : ρ → S.label) (i : ρ) :
    ‖S.points x i‖ ≤ S.width i * S.bulge := by
  change ‖S.width i • Ink.Sample.vector _ _ _ (x i)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (S.width_pos _).le]
  gcongr
  exact (Ink.Sample.spec S.t ι _ (by linarith : 1 ≤ 100*S.s)).2 _

variable [Fintype ρ]

/-- Size in either set of units. -/
def spill (U : ℝ) := Fintype.card ρ * U * S.fall

omit [Fintype ι] in
lemma spill_nonneg {U : ℝ} (h : 0 ≤ U) : 0 ≤ S.spill U := by unfold spill; positivity

/-- Cost per row of implementing predicted shear of block-norm bound U. -/
def cost (U : ℝ) :=
  S.C * (S.spill U * S.bulge) + 2 * exp (-(100*S.s)) * S.zoom

/-- Cost per row of switching to a shear within block-error δ. -/
def perturb (δ : ℝ) := S.spill δ * S.bulge * S.zoom

attribute [local instance] finiteLabel

namespace Pattern

variable {S} (P : S.Pattern)

/-- Bound for a shift with decreasing scale. -/
lemma shift_le {a : ρ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ {i j}, S.level j < S.level i → a j ≤ a i * S.fall)
    {U : ℝ} (hU : ∀ i j, ‖P.F i j‖ ≤ U)
    {x : ρ → V ι} {v : ℝ} (hv : 0 ≤ v) (hx : ∀ j, ‖x j‖ ≤ a j * v) (i : ρ) :
    ‖P.shift x i‖ ≤ S.spill U * v * a i := by
  calc
    _ ≤ ∑ _j : ρ, U * ((a i * S.fall) * v) := by
      apply norm_sum_le_of_le
      intro j _
      have ha' := ha i
      have hu := (norm_nonneg _).trans (hU i j)
      by_cases h0 : P.F i j = 0
      · rw [h0, zero_mulVec, norm_zero]
        positivity
      · exact (linfty_opNorm_mulVec ..).trans (mul_le_mul (hU i j)
          ((hx j).trans (mul_le_mul_of_nonneg_right (hs (P.lower h0)) hv))
          (norm_nonneg _) hu)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, spill]; ring

lemma near_id (hs : 1 ≤ S.s) {U : ℝ} (hU : ∀ i j, ‖P.F i j‖ ≤ U)
    {x : ρ → V ι} {v : ℝ} (hv : 0 ≤ v) (hx : ∀ j, ‖x j‖ ≤ S.blur j * v)
    (i : ρ) :
    ‖P.lin x i - x i‖ / S.blur i ≤ S.spill U * v := by
  rw [div_le_iff₀ (by positivity), lin_apply, add_sub_cancel_left]
  exact P.shift_le (fun i => (S.blur_pos i).le) (S.blur_le hs) hU hv hx i

lemma cost_le [DecidableEq ρ] (hs : 1 ≤ S.s) {U : ℝ} (hU : ∀ i j, ‖P.F i j‖ ≤ U)
    (i : ρ) :
    (𝔼 x, min 1 (‖P.lin (S.points x) i - S.points (P.spray x) i‖ / S.blur i)) ≤
      S.cost U := by
  refine (P.spray_cost hs i (r := S.spill U * S.bulge) ?_).trans ?_
  · intro x
    rw [div_le_iff₀ (by positivity)]
    exact P.shift_le (fun i => (S.width_pos i).le) S.width_le hU S.bulge_nonneg
      (S.points_bound hs x) i
  · unfold cost
    gcongr
    exact S.width_div hs i

lemma perturb_le (R : S.Pattern) (hs : 1 ≤ S.s) {δ : ℝ}
    (hδ : ∀ i j, ‖R.F i j - P.F i j‖ ≤ δ) (x : ρ → S.label) (i : ρ) :
    ‖R.lin (S.points x) i - P.lin (S.points x) i‖ / S.blur i ≤ S.perturb δ := by
  let D : S.Pattern := {
    F := fun i j => R.F i j - P.F i j
    lower := by
      intro i j h
      by_cases h0 : P.F i j = 0
      · rw [h0, sub_zero] at h
        exact R.lower h
      exact P.lower h0 }
  rw [R.lin_apply, P.lin_apply, add_sub_add_left_eq_sub,
    show R.shift (S.points x) i - P.shift (S.points x) i = D.shift (S.points x) i by
      simp [shift, D, sub_mulVec, Finset.sum_sub_distrib]]
  refine (div_le_div_of_nonneg_right (D.shift_le (fun i => (S.width_pos i).le)
    S.width_le hδ S.bulge_nonneg (S.points_bound hs x) i) (S.blur_pos _).le).trans ?_
  rw [perturb, mul_div_assoc]
  have h := S.spill_nonneg ((norm_nonneg _).trans (hδ i i))
  exact mul_le_mul_of_nonneg_left (S.width_div hs i) (mul_nonneg h S.bulge_nonneg)

lemma actual_cost [DecidableEq ρ] (R : S.Pattern) (hs : 1 ≤ S.s)
    {U δ : ℝ} (hU : ∀ i j, ‖P.F i j‖ ≤ U) (hδ : ∀ i j, ‖R.F i j - P.F i j‖ ≤ δ)
    (i : ρ) :
    (𝔼 x, min 1 (‖R.lin (S.points x) i - S.points (P.spray x) i‖ / S.blur i)) ≤
      S.perturb δ + S.cost U := by
  apply le_trans _ (add_le_add (Finset.expect_const Finset.univ_nonempty
    (s := Finset.univ (α := ρ → S.label)) _).le (P.cost_le hs hU i))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  have hp := P.perturb_le R hs hδ x i
  rw [add_min]
  refine le_min ((min_le_left ..).trans (le_add_of_nonneg_left
    (le_trans (by positivity) hp))) ((min_le_right ..).trans ?_)
  apply le_trans _ (add_le_add hp le_rfl)
  rw [← add_div]
  gcongr
  exact norm_sub_le_norm_sub_add_norm_sub ..

end Pattern
end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
