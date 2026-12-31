module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Calibration supplies sparks via charge perturbation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Calibration Price

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C}

private lemma spark_floor (k : P.Disp Q (1 / 10)) (m : ∀ X, Q.mass X ≤ 4 * P.mass X)
    (h : Probe S (Q.r (0 - 1 / 2))) :
    Spark S P (fun X => (Q.Z X).re) := by
  refine ⟨fun _ _ _ t => by rw [Q.add t, Complex.add_re],
    fun X => (Complex.abs_re_le_norm _).trans ((Q.norm_Z_le_mass X).trans (m X)),
    Q.r (0 - 1 / 2), h, fun X => ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (Q.r_nonneg ..)]
    exact (Q.r_le_mass ..).trans (m X)
  · intro X hx
    exact Q.r_low (Q.low_mono (k.low hx) (by norm_num))
  · intro X hx
    exact Q.r_ge (Q.high_ge (Q.high_mono (k.high hx) (by norm_num)))
  · intro X hx
    rw [Q.r_of_icc _, turnIm_sub_half, turnRe_zero_left]
    exact ⟨Q.high_ge (k.ge hx.1 (by norm_num)), Q.low_mono (k.low hx.2) (by norm_num)⟩

public theorem spark_close (h : Lit S Q) (k : P.Close Q (1 / 10)) :
    Spark S P (fun X => (Q.Z X).re) :=
  spark_floor k.disp (fun X => (k.mass X).trans (mul_le_mul_of_nonneg_right
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)) (P.mass_nonneg X))) (h _)

public theorem Ignited.spark {χ} (h : Ignited S P χ) : Spark S P χ := by
  obtain ⟨Q, d, m, h, e⟩ := h
  rw [← funext e]
  exact spark_floor (d.mono (by norm_num))
    (fun X => (m X).1.trans (mul_le_mul_of_nonneg_right (by norm_num) (P.mass_nonneg X))) h

variable [LocalAPI A] (r : Calibration.Regular S) (lit : Lit S P) (cp : P.Complete)
include r lit cp

public theorem admits_self : Admits S P P.Z :=
  (LocalAPI.deform r lit cp ((Disp.refl P).mono (by norm_num))
    (fun X => by rw [sub_self, norm_zero]; exact mul_nonneg (by norm_num) (P.mass_nonneg X))).mp lit

variable [Deformation]

public theorem ignitePlus_admitted {Z : C → ℂ} (az : Admits S P Z)
    (hz : IsCharge Z) (err : P.Error Z (1 / 100)) :
    IgnitedPlus S P (fun X => (Z X).re) := by
  obtain ⟨Q, _, rfl, d⟩ := Deformation.exists_price P Z _ cp hz (by norm_num) (by norm_num) err
  have g : P.Disp Q (1 / 8) := d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num))
  have k : P.Close Q (1 / 10) :=
    (g.close err (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num)
  have b : Real.exp (1 / 10) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨Q, err, d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num)),
    fun X => ⟨(k.mass X).trans (mul_le_mul_of_nonneg_right b (P.mass_nonneg X)),
      (k.symm.mass X).trans (mul_le_mul_of_nonneg_right b (Q.mass_nonneg X))⟩,
    ((LocalAPI.deform r lit cp g err).mpr az) _, fun _ => rfl⟩

public theorem ignitePlus_perturb {w : C → ℝ} (adm : w ∈ dir S P) (hw : IsCharge w)
    (b : Bound P w (1 / 100)) :
    IgnitedPlus S P (fun X => (P.Z X).re + w X) := by
  have az := admits_self r lit cp
  let Z (X) := P.Z X + w X
  have a : Admits S P Z := by
    simp only [Admits, Z, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    exact ⟨(dir S P).add_mem az.1 adm, az.2⟩
  have z : IsCharge Z := by
    intro _ _ _ t
    unfold Z
    rw [P.add t, hw t, Complex.ofReal_add, add_add_add_comm]
  have e : P.Error Z (1 / 100) := by
    intro X
    simpa only [Z, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using b X
  simpa [Z] using ignitePlus_admitted r lit cp a z e

public theorem ignite_admitted {Z : C → ℂ} (az : Admits S P Z)
    (hz : IsCharge Z) (err : P.Error Z (1 / 100)) :
    Ignited S P (fun X => (Z X).re) :=
  (ignitePlus_admitted r lit cp az hz err).broad

public theorem spark_admitted {Z : C → ℂ} (az : Admits S P Z)
    (hz : IsCharge Z) (err : P.Error Z (1 / 100)) :
    Spark S P (fun X => (Z X).re) :=
  (ignitePlus_admitted r lit cp az hz err).broad.spark

public theorem ignite_perturb {w : C → ℝ} (adm : w ∈ dir S P) (hw : IsCharge w)
    (b : Bound P w (1 / 100)) :
    Ignited S P (fun X => (P.Z X).re + w X) :=
  (ignitePlus_perturb r lit cp adm hw b).broad

public theorem spark_perturb {w : C → ℝ} (adm : w ∈ dir S P) (hw : IsCharge w)
    (b : Bound P w (1 / 100)) :
    Spark S P (fun X => (P.Z X).re + w X) :=
  (ignitePlus_perturb r lit cp adm hw b).broad.spark

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
