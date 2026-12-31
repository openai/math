module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Schur
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Schur complements and topology
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable {M} {D : M.Sq ι} {B : M.Rect ι κ} {C : M.Sq κ}

lemma PD.left (h : M.PD (M.attach D B C)) : M.PD D :=
  h.submatrix Sum.inl_injective

lemma PD.right (h : M.PD (M.attach D B C)) : M.PD C :=
  h.submatrix Sum.inr_injective

lemma PSD.left (h : M.PSD (M.attach D B C)) : M.PSD D := h.submatrix Sum.inl

lemma PSD.right (h : M.PSD (M.attach D B C)) : M.PSD C := h.submatrix Sum.inr

variable (M)

lemma pd_attach_swap : M.PD (M.attach D B C) ↔ M.PD (M.attach C Bᴴ D) := by
  rw [← M.attach_swap]
  exact (M.pd_submatrix_equiv _ (Equiv.sumComm ..)).symm

lemma psd_attach_swap : M.PSD (M.attach D B C) ↔ M.PSD (M.attach C Bᴴ D) := by
  rw [← M.attach_swap]
  exact (M.psd_submatrix_equiv _ (Equiv.sumComm ..)).symm

section schur
variable [Fintype κ]

lemma strip_schur :
    M.strip (M.schur D B C) =
      MatrixVolume.schur (M.strip D) (M.strip B) (M.strip C) := by
  simp [schur, MatrixVolume.schur, M.strip_mul, M.strip_inv]

lemma schur_eq : M.schur D B C = D - M.sandwich B (M.inv C) := rfl

lemma hermitian_schur (hD : D.IsHermitian) (hC : C.IsHermitian) :
    (M.schur D B C).IsHermitian :=
  hD.sub (M.hermitian_sandwich _ (M.hermitian_inv C hC))

@[simp] lemma schur_zero : M.schur D 0 C = D := by simp [schur]

lemma schur_submatrix (f : τ → ι) :
    (M.schur D B C).submatrix f f =
      M.schur (D.submatrix f f) (B.submatrix f id) C := rfl

end schur

variable [Fintype ι]

lemma factor_strip :
    MatrixVolume.factor M.a (M.strip D) = M.det D := by
  classical
  rw [MatrixVolume.factor, MatrixVolume.determinant_eq, M.det_eq, flat_eq]

variable {M}

lemma PD.det_pos (h : M.PD D) : 0 < M.det D := by
  rw [← M.factor_strip]
  exact ((M.pos_strip _).mpr h).factor_pos _

lemma PD.inv_anti (h : M.PD D) {E} (h' : M.PSD (E - D)) :
    M.PSD (M.inv D - M.inv E) := by
  rw [← M.psd_strip, strip_sub, M.strip_inv, M.strip_inv]
  exact MatrixVolume.inverse_anti ((M.pos_strip _).mpr h) ((M.psd_strip _).mpr h')

variable (M) [Fintype κ]

lemma pd_attach_iff (h : M.PD C) :
    M.PD (M.attach D B C) ↔ M.PD (M.schur D B C) := by
  rw [← M.pos_strip, ← M.pos_strip (M.schur D B C), strip_attach, strip_schur]
  exact MatrixVolume.pos_attach ((M.pos_strip _).mpr h)

lemma psd_attach (h : M.PD C) :
    M.PSD (M.attach D B C) ↔ M.PSD (M.schur D B C) := by
  rw [← M.psd_strip, ← M.psd_strip (M.schur D B C), strip_attach, strip_schur]
  exact MatrixVolume.psd_attach ((M.pos_strip _).mpr h)

variable {M}

lemma PD.schur (h : M.PD (M.attach D B C)) : M.PD (M.schur D B C) :=
  (M.pd_attach_iff h.right).mp h

lemma PD.det_attach (h : M.PD (M.attach D B C)) :
    M.det (M.attach D B C) = M.det C * M.det (M.schur D B C) := by
  have h' := (M.pos_strip _).mpr h
  rw [strip_attach] at h'
  simp only [← factor_strip, strip_attach, strip_schur]
  exact MatrixVolume.factor_attach h' _

lemma PD.inv_attach (h : M.PD (M.attach D B C)) :
    let Y := M.inv (M.schur D B C)
    let X := B * M.inv C
    M.inv (M.attach D B C) = M.attach Y (-(Y*X)) (M.inv C + Xᴴ * Y * X) := by
  dsimp
  apply M.strip_injective
  have h' := (M.pos_strip _).mpr h
  rw [strip_attach] at h'
  simpa [strip_attach, strip_mul, strip_inv, strip_schur] using MatrixVolume.inverse_attach h'

lemma PD.inv_left (h : M.PD (M.attach D B C)) :
    (M.inv (M.attach D B C)).submatrix Sum.inl Sum.inl = M.inv (M.schur D B C) := by
  rw [h.inv_attach]; rfl

omit [Fintype ι] [Fintype κ] in
lemma PD.swap (h : M.PD (M.attach D B C)) : M.PD (M.attach C Bᴴ D) :=
  M.pd_attach_swap.mp h

variable (M)

lemma pd_attach : M.PD (M.attach D B C) ↔ M.PD C ∧ M.PD (M.schur D B C) :=
  ⟨fun h => ⟨h.right, h.schur⟩, fun h => (M.pd_attach_iff h.1).mpr h.2⟩

lemma pd_attach_left :
    M.PD (M.attach D B C) ↔ M.PD D ∧ M.PD (M.schur C Bᴴ D) := by
  rw [M.pd_attach_swap, M.pd_attach]

@[simp] lemma pd_attach_zero :
    M.PD (M.attach D 0 C) ↔ M.PD D ∧ M.PD C := by rw [M.pd_attach, schur_zero, and_comm]

lemma det_attach_swap : M.det (M.attach D B C) = M.det (M.attach C Bᴴ D) := by
  rw [← M.attach_swap]
  exact (M.det_submatrix_equiv _ (Equiv.sumComm ..)).symm

lemma inv_attach_swap :
    (M.inv (M.attach D B C)).submatrix Sum.swap Sum.swap = M.inv (M.attach C Bᴴ D) := by
  rw [← M.attach_swap]
  exact (M.inv_submatrix_equiv _ (Equiv.sumComm ..)).symm

variable {M}

lemma PD.det_attach_left (h : M.PD (M.attach D B C)) :
    M.det (M.attach D B C) = M.det D * M.det (M.schur C Bᴴ D) := by
  rw [M.det_attach_swap, h.swap.det_attach]

lemma PD.inv_attach_left (h : M.PD (M.attach D B C)) :
    let Y := M.inv (M.schur C Bᴴ D)
    let X := M.inv D * B
    M.inv (M.attach D B C) = M.attach (M.inv D + X * Y * Xᴴ) (-(X*Y)) Y := by
  dsimp
  have h' : M.attach D B C = M.attach D Bᴴᴴ C := by rw [conjTranspose_conjTranspose]
  conv_lhs => rw [h', ← M.inv_attach_swap, h.swap.inv_attach, M.attach_swap]
  simp [h.left.inv.hermitian.eq, h.swap.schur.inv.hermitian.eq]

lemma PD.inv_right (h : M.PD (M.attach D B C)) :
    (M.inv (M.attach D B C)).submatrix Sum.inr Sum.inr = M.inv (M.schur C Bᴴ D) := by
  rw [h.inv_attach_left]; rfl

lemma PD.attach_zero (hD : M.PD D) (hC : M.PD C) : M.PD (M.attach D 0 C) :=
  M.pd_attach_zero.mpr ⟨hD, hC⟩

lemma PD.det_attach_zero (hD : M.PD D) (hC : M.PD C) :
    M.det (M.attach D 0 C) = M.det D * M.det C := by
  rw [(hD.attach_zero hC).det_attach, schur_zero, mul_comm]

lemma PD.inv_attach_zero (hD : M.PD D) (hC : M.PD C) :
    M.inv (M.attach D 0 C) = M.attach (M.inv D) 0 (M.inv C) := by
  rw [(hD.attach_zero hC).inv_attach]
  simp

lemma PSD.attach_zero (hD : M.PSD D) (hC : M.PSD C) : M.PSD (M.attach D 0 C) := by
  obtain ⟨F, rfl⟩ := hD.gram
  obtain ⟨G, rfl⟩ := hC.gram
  simpa [attach_zero_block, fromBlocks_conjTranspose, fromBlocks_multiply] using
    M.psd_gram (fromBlocks F 0 0 G)

variable (M)

@[simp] lemma psd_attach_zero : M.PSD (M.attach D 0 C) ↔ M.PSD D ∧ M.PSD C :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => h.1.attach_zero h.2⟩

lemma psd_attach_gram [Fintype τ] (F : M.Rect ι τ) (G : M.Rect κ τ) :
    M.PSD (M.attach (F*Fᴴ) (F*Gᴴ) (G*Gᴴ)) := by
  simpa [attach, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols] using
    M.psd_gram (fromRows F G)

variable {M}

lemma PSD.attach_sandwich {S : M.Sq τ} [Fintype τ]
    (h : M.PSD S) (F : M.Rect ι τ) (G : M.Rect κ τ) :
    M.PSD (M.attach (F*S*Fᴴ) (F*S*Gᴴ) (G*S*Gᴴ)) := by
  obtain ⟨T, rfl⟩ := h.gram
  simpa [Matrix.mul_assoc] using M.psd_attach_gram (F*T) (G*T)

lemma PD.schur_mono (h : M.PD (M.attach D B C))
    {D' B' C'} (hp : M.PSD (M.attach D' B' C' - M.attach D B C)) :
    M.PSD (M.schur D' B' C' - M.schur D B C) := by
  have h' := h.of_sub hp
  have t := (h.inv_anti hp).submatrix Sum.inl
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, h.inv_left, h'.inv_left] at t
  simpa only [h.schur.inv_inv, h'.schur.inv_inv] using h'.schur.inv.inv_anti t

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## Continuity and compactness
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

open Set Filter Topology

lemma continuous_theta : Continuous (fun x => M.theta x) :=
  M.theta.continuous_of_finiteDimensional

@[fun_prop] lemma continuous_square : Continuous (M.square (ι := ι)) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [M.square_apply]
  fun_prop

lemma isClosed_hermitian : IsClosed {X : M.Sq ι | X.IsHermitian} :=
  isClosed_eq (by fun_prop : Continuous fun X : M.Sq ι => Xᴴ) continuous_id

variable {E : Type*} [TopologicalSpace E]

@[fun_prop] lemma continuous_attach {A : E → M.Sq ι} {B : E → M.Rect ι κ} {C : E → M.Sq κ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) :
    Continuous (fun t => M.attach (A t) (B t) (C t)) := by
  apply continuous_matrix
  rintro (i|i) (j|j) <;> simp only [attach, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply] <;>
    fun_prop

variable [Fintype ι]

lemma continuous_tr : Continuous (fun X : M.Sq ι => M.tr X) :=
  M.tr.continuous_of_finiteDimensional

lemma continuous_eval {X Y : E → M.Sq ι}
    (hx : Continuous X) (hy : Continuous Y) :
    Continuous (fun t => M.eval (X t) (Y t)) := by
  simp_rw [M.eval_apply]
  exact M.continuous_tr.comp (by fun_prop : Continuous fun t => X t * Y t)

lemma isClosed_psd : IsClosed {X : M.Sq ι | M.PSD X} := by
  simp_rw [M.psd_iff, Set.ofPred_and, Set.ofPred_forall]
  exact M.isClosed_hermitian.inter (isClosed_iInter fun _ =>
    isClosed_le continuous_const (M.continuous_eval continuous_id continuous_const))

@[fun_prop] lemma continuous_det : Continuous (M.det (ι := ι)) := by
  have hn := M.n_pos
  have ha : 0 ≤ M.a / M.n := div_nonneg M.a_pos.le (by positivity)
  rw [show M.det (ι := ι) = _ from funext (fun _ => M.factor_strip.symm)]
  unfold MatrixVolume.factor
  exact (MatrixVolume.continuous_determinant.comp M.continuous_strip).rpow_const
    (fun _ => .inr ha)

lemma isClosedEmbedding_strip [Fintype κ] :
    IsClosedEmbedding (M.strip (ι := ι) (κ := κ)) :=
  LinearMap.isClosedEmbedding_of_injective (f := M.stripLinear)
    (LinearMap.ker_eq_bot.mpr M.strip_injective)

variable {M} {Y : M.Sq ι}

lemma PD.continuousAt_inv (hy : M.PD Y) : ContinuousAt M.inv Y := by
  apply M.isClosedEmbedding_strip.isEmbedding.continuousAt_iff.mpr
  rw [show M.strip ∘ M.inv = MatrixVolume.inverse ∘ M.strip (ι := ι) from funext M.strip_inv]
  exact (MatrixVolume.continuousAt_inverse ((M.pos_strip _).mpr hy)).comp
    M.continuous_strip.continuousAt

lemma PD.coercive (hy : M.PD Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ X, M.PSD X → ‖X‖ ≤ C * M.eval Y X := by
  let S := Metric.sphere 0 1 ∩ {X : M.Sq ι | M.PSD X}
  have hs : IsCompact S :=
    (isCompact_sphere _ _).inter_right M.isClosed_psd
  have hp X (hx : X ∈ S) : 0 < M.eval Y X :=
    hy.eval_pos hx.2 (by rintro rfl; simpa using hx.1)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn
    ((M.eval Y).continuous_of_finiteDimensional.continuousOn.inv₀
      (fun X hx => (hp X hx).ne'))
  refine ⟨max 1 C, by positivity, fun X hx => ?_⟩
  by_cases h : X = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have hu : ‖X‖⁻¹ • X ∈ S := ⟨by simp [norm_smul, h], hx.smul (by positivity)⟩
  apply (div_le_iff₀ (hy.eval_pos hx h)).mp
  calc
    _ = (M.eval Y (‖X‖⁻¹ • X))⁻¹ := by simp [div_eq_mul_inv, mul_comm]
    _ ≤ ‖(M.eval Y (‖X‖⁻¹ • X))⁻¹‖ := le_abs_self _
    _ ≤ _ := (hC _ hu).trans (le_max_right _ _)

lemma PD.isCompact_sublevel (hy : M.PD Y) (r : ℝ) :
    IsCompact {X | M.PSD X ∧ M.eval Y X ≤ r} := by
  obtain ⟨C, hC, h⟩ := hy.coercive
  refine (isCompact_closedBall 0 (C*r)).of_isClosed_subset ?_ ?_
  · exact M.isClosed_psd.inter
      (isClosed_le (M.eval Y).continuous_of_finiteDimensional continuous_const)
  · rintro X ⟨hx, hxr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h X hx).trans (mul_le_mul_of_nonneg_left hxr hC.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
