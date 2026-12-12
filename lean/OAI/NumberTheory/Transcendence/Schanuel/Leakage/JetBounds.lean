module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Modes
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport

/-!
# Norm bounds for meromorphic jets

Temperature-scale operator-norm bounds for meromorphic travel jets.
These follow from `Meromorphic.TransportEstimates`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation Filter
open scoped Matrix.Norms.L2Operator Topology
open Real (exp)

variable {ι : Type} {w : ThermalScale ι} {D : ι → ℕ} {η H : ℝ}

section
variable {E : ι → Type*} [∀ i, Norm (E i)] {f : ∀ i, E i}

/-- Absorb an arbitrary fixed overhead. -/
lemma bound_exp_with_cost (B : ℝ) (cost : ι → ℝ) {r : ℝ}
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B + cost i))
    (hc : ∀ᶠ i in w.U, w.temp i * cost i ≤ r) : Bound w f r := by
  have lim : Tendsto (fun i => w.temp i * B + r) w.U (𝓝 r) := by
    simpa using ((tendsto_temp_zero w).mul_const B).add_const r
  apply bound_exp_of_tendsto lim
  filter_upwards [h, hc] with i hi hci
  apply hi.trans (Real.exp_le_exp.mpr ?_)
  rw [le_div_iff₀ (w.temp_pos i)]
  linarith

lemma Tuned.bound_exp_pos (tune : Tuned w D η H) (B : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B + a * D i)) :
    Bound w f (a * 4 * η / H) := by
  refine bound_exp_with_cost B (fun i => a * D i) h ?_
  filter_upwards [tune.2.2] with i hi
  rw [le_div_iff₀ tune.2.1]
  linarith only [mul_le_mul_of_nonneg_left hi.2 ha]

lemma Tuned.bound_exp_neg (tune : Tuned w D η H) (B : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B - a * D i)) :
    Bound w f (-a * η / H) := by
  refine bound_exp_with_cost B (fun i => -(a * D i)) h ?_
  filter_upwards [tune.2.2] with i hi
  rw [le_div_iff₀ tune.2.1]
  linarith only [mul_le_mul_of_nonneg_left hi.1 ha]

end

open Curves Meromorphic

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
    {Z : ι → Type u} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    {J : ℝ} {p q : ∀ i, Point A (Z i)}

/-- Exponential norm bound for the exact travel matrix.
The compact-core depth J is fixed on the thermal scale, and
independent of tuning depth H. -/
lemma Tuned.trip_bound (tune : Tuned w D η H) (sheetTransport : TransportEstimates.{u}) (hA : 0 < A.deg)
    (hJ : 1 ≤ J) (hp : ∀ᶠ i in w.U, Core L J (p i).z) (hq : ∀ᶠ i in w.U, Core L J (q i).z) :
    Bound w (fun i => exactTransport (p i) (q i) (D i)) (4000 * J * η / H) := by
  obtain ⟨B, -, bd⟩ := sheetTransport.bounds hA J J hJ
  rw [show 4000*J = 1000*J*4 by ring]
  refine tune.bound_exp_pos B (by linarith) ?_
  filter_upwards [hp, hq] with i hp hq
  exact (bd _).norm_exactTransport _ _ _ hp hq

/-- Short travel: strictly negative exponent for the difference from identity. -/
lemma Tuned.short_bound (tune : Tuned w D η H) (sheetTransport : TransportEstimates.{u}) (hA : 0 < A.deg)
    (hJ : 1 ≤ J) (hp : ∀ᶠ i in w.U, Core L J (p i).z)
    (hq : ∀ᶠ i in w.U, dist (q i).z (p i).z ≤ exp (-1000*J))
    (hm : ∀ᶠ i in w.U, (p i).move (q i).z = q i) :
    Bound w (fun i => exactTransport (p i) (q i) (D i) - 1) (-J * η / H) := by
  obtain ⟨B, -, bd⟩ := sheetTransport.bounds hA J J hJ
  refine tune.bound_exp_neg B (by linarith) ?_
  filter_upwards [hp, hq, hm] with i hp hq hm
  exact (bd _).short _ _ _ hp hq hm

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
