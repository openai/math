module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds Matrix Real
open scoped Kronecker

section
variable {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (f : ValuationType) (t : ℝ) (A B : Matrix X X ℂ)

def tide : ℝ := t * log (f.v A.det) / Fintype.card X

@[simp] theorem tide_one : tide f t (1 : Matrix X X ℂ) = 0 := by simp [tide]

theorem tide_reindex (e : X ≃ Y) :
    tide f t (reindex e e A) = tide f t A := by
  rw [tide, tide, det_reindex_self, Fintype.card_congr e]

theorem tide_mul {A B : Matrix X X ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) :
    tide f t (A * B) = tide f t A + tide f t B := by
  rw [tide, tide, tide, det_mul, map_mul, log_mul (f.v.ne_zero a) (f.v.ne_zero b),
    mul_add, add_div]

theorem tide_mulGL (g h : GL X ℂ) :
    tide f t (g * h).val = tide f t g.val + tide f t h.val :=
  tide_mul f t g.det_ne_zero h.det_ne_zero

theorem tide_inv (g : GL X ℂ) : tide f t (g⁻¹).val = -tide f t g.val :=
  eq_neg_of_add_eq_zero_left (by rw [← tide_mulGL, inv_mul_cancel]; exact tide_one ..)

theorem tide_kron [Nonempty X] [Nonempty Y]
    {A : Matrix X X ℂ} {B : Matrix Y Y ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) :
    tide f t (A ⊗ₖ B) = tide f t A + tide f t B := by
  rw [tide, tide, tide, det_kronecker, map_mul, map_pow, map_pow,
    log_mul (pow_ne_zero _ (f.v.ne_zero a)) (pow_ne_zero _ (f.v.ne_zero b)),
    log_pow, log_pow, Fintype.card_prod, Nat.cast_mul]
  field_simp

theorem tide_zero_iff [Nonempty X] {t : ℝ} (ht : 0 < t)
    {A : Matrix X X ℂ} (a : A.det ≠ 0) : tide f t A = 0 ↔ f.v A.det = 1 := by
  have pos := f.v.pos a
  rw [tide, div_eq_zero_iff, mul_eq_zero]
  simp [log_eq_zero, ht.ne', pos.ne', Fintype.card_ne_zero, show f.v A.det ≠ -1 by linarith]

open OAI.NumberTheory.Transcendence.Schanuel
open Spectrum

theorem abs_tide_le [Nonempty X]
    {t c : ℝ} {A B : Matrix X X ℂ} (ht : 0 < t)
    (a : f.On A (Real.exp (c/t))) (h : A * B = 1)
    (b : f.On B (Real.exp (c/t))) : |tide f t A| ≤ c := by
  have surj := mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h⟩
  have bd (p : X → ℝ) (hp : ∀ x, |p x| ≤ c/t) :
      |∑ x, p x| ≤ Fintype.card X * (c/t) := by
    rw [show (Fintype.card X : ℝ) * (c/t) = ∑ _ : X, c/t by simp]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun x _ => hp x))
  have : |log (f.v A.det)| ≤ Fintype.card X * (c/t) := by
    cases f
    · let s := LogSVD.choose A surj
      change |log ‖A.det‖| ≤ _
      rw [← depth_square, s.depth_eq]
      exact bd _ (s.abs_pitch_le (ValuationType.on_arch.mp a) h (ValuationType.on_arch.mp b))
    · let s := ValuedSVD.choose A surj
      change |log (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν A.det)| ≤ _
      rw [← depth_squareₚ, s.depth_eq]
      exact bd _ (s.abs_pitch_le ((OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp a) h ((OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp b))
  rw [tide, abs_div, abs_mul, abs_of_pos ht, Nat.abs_cast,
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left this ht.le).trans (by field_simp; exact le_rfl)

theorem tide_pmat (e : X ≃ X) : tide f t (e.pmat ℂ) = 0 := by
  rw [tide, Equiv.det_pmat]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> simp [h]

end

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {m : ValuedScale ι} {X : Reg ι} {G : Reg ι → Type*}

/-- Matrix pair at a square twist as a unit. -/
def hereGL {W : Safe m} (d : Mov W W) (i : ι) : GL (W i) ℂ :=
  ⟨d.mat i, d.back i, d.forward i, d.backward i⟩

@[simp] theorem hereGL_val {W : Safe m} (d : Mov W W) (i) :
    (hereGL d i).val = d.mat i := rfl

@[simp] theorem hereGL_inv_val {W : Safe m} (d : Mov W W) (i) :
    ((hereGL d i)⁻¹).val = d.back i := rfl

namespace Script

variable (i : ι)

theorem hereGL_eval (p : Program m G) (s : Script G X) :
    hereGL (s.eval p) i = s.denote i (fun Y g => hereGL (p Y g) i) := by
  induction s with
  | leaf | perm => rfl
  | seq _ _ a b | tensor _ _ a b =>
    rw [denote, ← a, ← b]; rfl
  | reindex e s a =>
    rw [denote, ← a]
    apply Units.ext
    change (e i).pmat ℂ * ((s.eval p).mat i * (e i).symm.pmat ℂ) =
      Matrix.reindex (e i) (e i) ((s.eval p).mat i)
    rw [Equiv.reindex_pmat, Matrix.mul_assoc]

theorem eval_mat (p : Program m G) (s : Script G X) :
    (s.eval p).mat i = (s.denote i fun Y g => hereGL (p Y g) i).val := by
  rw [← hereGL_eval, hereGL_val]

variable (f : ValuationType) (t : ℝ) (h : ∀ Y, G Y → GL (Y i) ℂ)

theorem tide_denote (s : Script G X) :
    tide f t (s.denote i h).val =
      (s.gates.map fun g => tide f t (h g.1 g.2).val).sum := by
  induction s with
  | leaf => simp [denote]
  | perm => exact tide_pmat ..
  | seq _ _ a b => rw [denote, gates, tide_mulGL, a, b, List.map_append, List.sum_append, add_comm]
  | tensor _ _ a b =>
    rw [denote, gates, List.map_append, List.sum_append, ← a, ← b]
    exact tide_kron f t (GeneralLinearGroup.det_ne_zero _) (GeneralLinearGroup.det_ne_zero _)
  | reindex _ _ a => rw [denote, gates, ← a]; exact tide_reindex ..

theorem abs_tide_denote_le {a : ℝ} {s : Script G X}
    (p : s.All fun Y g => |tide f t (h Y g).val| ≤ a) :
    |tide f t (s.denote i h).val| ≤ s.gates.length * a := by
  rw [tide_denote]
  simp only [all_iff] at p
  generalize s.gates = l at *
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add (p g (by simp))
      (ih (fun x hx => p x (List.mem_cons_of_mem _ hx))))

end Script

end OAI.NumberTheory.Transcendence.VolumeComparison
