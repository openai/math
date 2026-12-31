module

public import OAI.NumberTheory.Langlands.Probe.Gauge
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Using probe cost gauges
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Topology

variable {ι : Type} [Fintype ι] {z w : ι → ℂ}

namespace Gauge

variable (B B' : Gauge ι)

/-- Evaluation cost for tests with widths bounded by `r`. -/
def range (z : ι → ℂ) (r : ℝ) : ℝ :=
  B.eval ‖fun i => (|(z i).re| + r) / (z i).im‖

lemma range_pos (z : ι → ℂ) (r : ℝ) : 0 < B.range z r := B.eval_pos _

/-- Cost for lifting mass bounds from evaluations. Also bounds
cost for changing parameter. -/
def lift (z w : ι → ℂ) : ℝ := B'.recover w 0 1 1 * B.range z 1

lemma lift_pos (z w : ι → ℂ) : 0 < B.lift B' z w :=
  mul_pos (B'.recover_pos ..) (B.range_pos ..)

end Gauge

variable {C D A A' : TriCat.{0}} {d d' : ι → ℕ} {B B' : Gauge ι}
  {Γ : (ι → ℚ) → C ⥤ A} {Δ : (ι → ℚ) → D ⥤ A'}
  {V : Price C} {W : Price D} {P : Price A} {Q : Price A'}

variable (h : Funded d B Γ P V z)

include h

lemma Funded.range (hz : z ∈ upper) {r : ℝ} {x : ι → ℚ}
    (hx : ∀ i, |(x i : ℝ)| ≤ r) (X : C) :
    P.mass ((Γ x).obj X) ≤ B.range z r * V.mass X := by
  refine h.eval (R := ‖fun i => (|(z i).re| + r) / (z i).im‖) ?_ X
  intro i
  refine (abs_add_le _ _).trans ((add_le_add_right (hx i) _).trans ?_)
  rw [← div_le_iff₀ (hz i)]
  exact (le_abs_self _).trans (norm_le_pi_norm (fun i => (|(z i).re| + r) / (z i).im) i)

lemma Funded.eval_mass (hz : z ∈ upper) (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((Γ x).obj X) ≤ K * V.mass X :=
  ⟨_, B.range_pos z ‖real x‖, h.range hz (norm_le_pi_norm (real x))⟩

lemma Funded.recover (x) {r δ} (hr : 0 < r) (hδ : 0 < δ) (X : C) {e} (he : 0 ≤ e)
    (bound : ∀ t ∈ B.tests z x r δ, P.mass ((Γ t).obj X) ≤ e) :
    V.mass X ≤ B.recover z x r δ * e := by
  obtain ⟨_, q, _, hq⟩ := V.bounded X
  have tail := h.recover_lower x hr hδ X (q + (left d z x + δ)) he
    (fun t ht => (P.mass_lower_le _ _).trans (bound t ht))
  rwa [add_sub_cancel_right, V.mass_lower_low hq] at tail

lemma Funded.recover_mass :
    ∃ (s : Finset (ι → ℚ)) (K : ℝ), 0 < K ∧
      ∀ (X : C) (e : ℝ), 0 ≤ e → (∀ x ∈ s, P.mass ((Γ x).obj X) ≤ e) → V.mass X ≤ K * e :=
  ⟨_, _, B.recover_pos z 0 1 1, fun X _ => h.recover 0 one_pos one_pos X⟩

lemma Funded.lift (hz : z ∈ upper) (k : Funded d' B' Δ Q W w)
    {X : C} {Y : D} {e} (he : 0 ≤ e)
    (bound : ∀ x ∈ B'.tests w 0 1 1, Q.mass ((Δ x).obj Y) ≤ e * P.mass ((Γ x).obj X)) :
    W.mass Y ≤ B.lift B' z w * e * V.mass X := by
  have h0 := mul_nonneg he (mul_nonneg (B.range_pos z 1).le (V.mass_nonneg X))
  calc
    _ ≤ B'.recover w 0 1 1 * (e * (B.range z 1 * V.mass X)) := by
      refine k.recover 0 one_pos one_pos Y h0 fun x hx =>
        (bound x hx).trans (mul_le_mul_of_nonneg_left (h.range hz (fun i => ?_) X) he)
      simpa using (k.near 0 one_pos one_pos x hx i).le
    _ = _ := by rw [Gauge.lift]; ring

lemma Funded.move (hz : z ∈ upper) {W : Price C} (k : Funded d B Γ P W w) (X) :
    W.mass X ≤ B.lift B z w * V.mass X := by
  simpa using h.lift hz k (X := X) (Y := X) zero_le_one (by simp)

lemma Funded.dist_tests (y : ι → ℚ) {r δ} (hr : 0 < r) (hδ : 0 < δ)
    {t} (ht : t ∈ B.tests z (real y) r δ) : dist t y < r := by
  apply (dist_pi_lt_iff hr).2
  intro i
  rw [Rat.dist_eq]
  exact h.near _ hr hδ _ ht i

lemma Funded.recover_ge {p X} (y)
    (bound : ∀ᶠ x in 𝓝 y, P.Ge p ((Γ x).obj X)) : V.Ge (p - left d z (real y)) X := by
  obtain ⟨r, hr, hpr⟩ := Metric.eventually_nhds_iff.mp bound
  intro q hq
  let δ := (p - left d z (real y) - q) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have tail := h.recover_lower (real y) hr hδ X (p - δ) le_rfl fun t ht =>
    (P.mass_of_isZero (P.lower_zero (hpr (h.dist_tests y hr hδ ht) (sub_lt_self _ hδ)))).le
  rw [show p - δ - (left d z (real y) + δ) = q by dsimp [δ]; ring, mul_zero] at tail
  exact (V.cut q X).high_iff.mpr (V.mass_eq_zero_iff.mp (le_antisymm tail (V.mass_nonneg _)))

lemma Funded.recover_low {p X} (y)
    (bound : ∀ᶠ x in 𝓝 y, P.Low p ((Γ x).obj X)) : V.Low (p + right d z (real y)) X := by
  obtain ⟨r, hr, hpr⟩ := Metric.eventually_nhds_iff.mp bound
  refine V.low_of_forall fun q hq => ?_
  let δ := q - (p + right d z (real y))
  have hδ : 0 < δ := sub_pos.mpr hq
  have tail := h.recover_upper (real y) hr hδ X p le_rfl fun t ht =>
    (P.mass_of_isZero (P.upper_zero (hpr (h.dist_tests y hr hδ ht)))).le
  rw [show p + (right d z (real y) + δ) = q by dsimp [δ]; ring, mul_zero] at tail
  exact (V.cut q X).low_iff.mpr (V.mass_eq_zero_iff.mp (le_antisymm tail (V.mass_nonneg _)))

end OAI.NumberTheory.Langlands.Probe
