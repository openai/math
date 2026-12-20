module

public import OAI.NumberTheory.ShaAV.MX.Eval.Basic
public import OAI.NumberTheory.ShaAV.Inf.Standard

/-!
# Formula for evaluation of atoms

An upstairs word and a downstairs word, each divided by the appropriate
frame power, can be evaluated independently and multiplied. This works
on infinitesimal arcs as well. With Lean's inverse convention (zero
for a nonunit) the identity even holds in case of a pole.
-/

public section
noncomputable section

namespace SAV.MX

open MvPowerSeries hiding X

lemma series_cancel {σ : Type*} {F : MvPowerSeries σ ℂ} (h : IsUnit F) :
    F * F⁻¹ = 1 := by
  rw [← series_inverse, Ring.mul_inverse_cancel F h]

lemma series_inv_cancel {σ : Type*} {F : MvPowerSeries σ ℂ} (h : IsUnit F)
    (G : MvPowerSeries σ ℂ) :
    F * (F * G)⁻¹ = G⁻¹ := by
  rw [MvPowerSeries.mul_inv_rev, mul_comm _ F⁻¹, ← mul_assoc, series_cancel h, one_mul]

variable (X : AV) [X.Standard]
variable (b : X.ι → ℂ) (l m n : ℕ) {σ : Type*} (t : X.Arc σ)

lemma form_down (i : X.ι) :
    t.form (4 ^ l) (down X l i) =
      t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord i := by
  unfold down
  simpa only [natAbs_sq, zpow_smul] using t.form_normer (2 ^ l) i

lemma form_frame :
    t.form (4 ^ l) (frame X b l) =
      t.normer (2 ^ l) * ∑ i, C (b i) * ((2 ^ l : ℕ) • t).coord i := by
  rw [frame_eq, t.form_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [t.form_smul _ (down_mem X l i), form_down, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_left_comm ..
  · exact fun i _ => Submodule.smul_mem _ _ (down_mem X l i)

lemma form_atom (a : Atom X l m n) :
    t.form (4 ^ l * (m + n)) (atom X l m n a) =
      (∏ i, t.coord (a.1 i)) *
      ((∏ i, ((2 ^ l : ℕ) • t).coord (a.2 i)) * t.normer (2 ^ l) ^ n) := by
  have h := t.form_mul (prod_forms_mem Finset.univ fun i _ => X.var_mem (a.1 i))
    (prod_forms_mem Finset.univ fun i _ => down_mem X l (a.2 i))
  rw [prod_form t Finset.univ (fun i _ => X.var_mem (a.1 i)),
    prod_form t Finset.univ (fun i _ => down_mem X l (a.2 i))] at h
  rw [atom_eq, mul_add, mul_comm _ (_ ^ n)]
  simpa [form_down, Finset.prod_mul_distrib] using h

private lemma split_mul {R : Type*} [CommSemiring R]
    (u v r f : R) (m n : ℕ) :
    (u * (v * r^n)) * f ^ (m + n) =
      (u * f^m) * (v * (r * f)^n) := by ring

lemma frameEval_atom (a : Atom X l m n) :
    frameEval X b l (m + n) t (atom X l m n a) =
      ((∏ i, t.coord (a.1 i)) * (t.form (4 ^ l) (frame X b l))⁻¹ ^ m) *
      ((∏ i, ((2 ^ l : ℕ) • t).coord (a.2 i)) *
        (∑ i, C (b i) * ((2 ^ l : ℕ) • t).coord i)⁻¹ ^ n) := by
  rw [frameEval, form_atom, split_mul, form_frame, series_inv_cancel (t.unit_normer _)]

end SAV.MX
