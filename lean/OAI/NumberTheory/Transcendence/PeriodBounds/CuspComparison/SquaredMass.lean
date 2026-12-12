module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseGauge

/-! # Diffuse lists of frequency vectors

We only need that pairing such frequencies with any vector costs a
bounded second moment per squared norm. Estimates here are independent of
vector dimension.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Finset

variable {X Q R J : Type}

/-- Simultaneous exponent as a dot product. -/
def choir [Fintype J] (z : X → J → ℂ) (w : Q → J → ℂ) : X → Q → ℂ :=
  fun x q => z x ⬝ᵥ w q

/-- Repeat a list independently. -/
def chorus (J : Type) (w : Q → ℂ) : (J → Q) → J → ℂ := fun q j => w (q j)

def massSq [Fintype J] {E : Type} [SeminormedAddCommGroup E] (b : J → E) : ℝ := ∑ j, ‖b j‖ ^ 2

private lemma massSq_nn [Fintype J] (b : J → ℂ) : 0 ≤ massSq b := sum_nonneg fun _ _ => sq_nonneg _

variable [Digit] [Alphabet Q] [Alphabet R] [Fintype J]

def Diffuse (w : Q → J → ℂ) (d : ℝ) : Prop :=
  ∀ b, moment (fun q => b ⬝ᵥ w q) ≤ d * massSq b

namespace Diffuse

variable {w v : Q → J → ℂ} {d g : ℝ}

lemma mono (h : Diffuse w d) (le : d ≤ g) : Diffuse w g :=
  fun b => (h b).trans (mul_le_mul_of_nonneg_right le (massSq_nn _))

lemma neg (h : Diffuse w d) : Diffuse (-w) d := by
  intro b
  simpa [moment] using h b

lemma add (h : Diffuse w d) (h' : Diffuse v g) : Diffuse (w + v) (2*(d+g)) := by
  intro b
  rw [mul_assoc, add_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (h b) (h' b)) (by norm_num))
  simp only [moment, Pi.add_apply, dotProduct_add]
  rw [← Law.avg_add, ← Law.avg_const_mul]
  apply Law.avg_mono
  intro q _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
  nlinarith [sq_nonneg (‖b ⬝ᵥ w q‖ - ‖b ⬝ᵥ v q‖)]

lemma sub (h : Diffuse w d) (h' : Diffuse v g) : Diffuse (w - v) (2*(d+g)) :=
  by rw [sub_eq_add_neg]; exact h.add h'.neg

lemma perm (h : Diffuse w d) (e : R ≃ Q) : Diffuse (w ∘ e) d := by
  intro b
  refine le_trans (le_of_eq ?_) (h b)
  rw [moment, moment, ← map_unif e, Law.avg_map]; rfl

lemma fst (h : Diffuse w d) : Diffuse (fun x : Q × R => w x.1) d := by
  intro b
  simpa [moment, unif_prod, Law.avg_prod] using h b

lemma snd (h : Diffuse w d) : Diffuse (fun x : R × Q => w x.2) d :=
  h.fst.perm (Equiv.prodComm ..)

lemma single (h : Diffuse w d) (j : J) : moment (fun q => w q j) ≤ d := by
  classical
  simpa [massSq, Pi.single_apply, apply_ite] using h (Pi.single j 1)

lemma choir_gauge (hd : 0 ≤ d) (h : Diffuse w d)
    [Alphabet X] {z : X → J → ℂ} (hz : ∀ x, massSq (z x) ≤ g * Nat.card J) :
    gauge (choir z w) ≤ √(2 * (d * g)) * √(Nat.card J) := by
  rw [← Real.sqrt_mul' _ (by positivity), mul_assoc, mul_assoc d]
  apply Real.sqrt_le_sqrt
  gcongr
  apply Law.avg_le
  intro x _
  apply le_trans _ ((h _).trans (mul_le_mul_of_nonneg_left (hz x) hd))
  unfold moment
  exact Law.avg_mono _ fun _ _ => sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    (Complex.re_le_norm _)

lemma of_mass (h : ∀ q, massSq (w q) ≤ d) : Diffuse w d := by
  intro b
  apply Law.avg_le
  intro q _
  rw [mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_left (h q) (massSq_nn _))

private lemma cancel_half (x y : Q → ℂ) (e : Q ≃ Q)
    (h : ∀ q, x (e q) + y (e q) = x q - y q) :
    moment (x+y) = moment x + moment y := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [two_mul]
  conv => lhs; rhs; rw [moment, ← map_unif e, Law.avg_map]
  unfold moment
  rw [← Law.avg_add, ← Law.avg_add, ← Law.avg_const_mul]
  apply Law.avg_congr
  intro q _
  rw [Pi.add_apply, Pi.add_apply, h]
  exact parallelogram_law_with_norm ℝ ..

lemma iid {z : Q → ℂ} (sym : EvenList z) (hz : ∀ q, ‖z q‖ ≤ d) :
    Diffuse (chorus J z) (d^2) := by
  classical
  obtain ⟨e,he⟩ := sym
  intro b
  unfold massSq dotProduct chorus
  induction (univ : Finset J) using Finset.induction_on with
  | empty => simp [moment]
  | @insert i s hi ih =>
    simp only [sum_insert hi, mul_add]
    let x (q : J → Q) := ∑ j ∈ s, b j * z (q j)
    let y (q : J → Q) := b i * z (q i)
    let p : (J → Q) ≃ (J → Q) :=
      Equiv.piCongrRight (fun j => if j = i then e else Equiv.refl _)
    change moment (y+x) ≤ _
    rw [add_comm y, cancel_half _ _ p, add_comm (moment x)]
    · refine add_le_add ?_ ih
      apply Law.avg_le
      intro q _
      dsimp [y]
      rw [norm_mul, mul_pow, mul_comm _ (‖z _‖ ^ 2)]
      gcongr
      exact hz _
    · intro q
      have hx : x (p q) = x q := by
        refine sum_congr rfl (fun j hj => ?_)
        have : j ≠ i := by rintro rfl; contradiction
        simp [p, this]
      simp [hx, y, p, he, sub_eq_add_neg]

end Diffuse
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
