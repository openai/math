module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Hilbert
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.FourierConv
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.Analysis.Langlands.Integral

/-!
# Cell convolution idempotents already K-trig
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands GroupTheory.Langlands MeasureTheory.Langlands

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


open scoped Frobenius

def Mode.idol (i : Mode L) : C(L.G, ℂ) := ⟨i.e,i.continuous_e⟩

private lemma qnorm (X : UDual L.G) (A : X.Mat) (f : C(L.G,ℂ)) :
    ‖A * X.fourier f‖ ≤ ‖f‖ * ‖A‖ := by
  have hi : Integrable f (haarProb L.G) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [UDual.fourier,URep.fourier, ← integral_matrix_mul_left (X.urep.integrable_fourier hi)]
  apply (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖A‖) _).trans
  · simp
  refine ae_of_all _ fun x => ?_
  rw [mul_smul_comm,norm_smul,Matrix.frobenius_norm_mul_unitary _ (X.urep.unitary _)]
  gcongr
  exact f.norm_coe_le_norm x

lemma Mode.idol_trig (i : Mode L) : i.idol ∈ trig L.G := by
  rw [mem_trig_iff_finite_fourier_support]
  obtain ⟨g,hg,gd⟩ := (dense_trig L.G).exists_dist_lt i.idol one_pos
  apply (finite_fourier_support hg).subset
  intro X hn hb
  let A := X.fourier i.idol
  have h := qnorm X A (i.idol - g)
  have ii : Integrable i.e (haarProb L.G) := i.e.signal.integrable
  have eq : A * A = A := by
    have hx := X.fourier_mulConv ii ii
    change X.fourier (i.e * i.e : Frame L) = A * A at hx
    rw [← hx,i.square]
    rfl
  rw [← UDual.fourierCLM_apply,map_sub, UDual.fourierCLM_apply,
    UDual.fourierCLM_apply,hb,sub_zero,eq] at h
  rw [dist_eq_norm] at gd
  exact h.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) gd)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
