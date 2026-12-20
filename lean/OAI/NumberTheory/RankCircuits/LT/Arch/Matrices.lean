module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Basic
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Archimedean matrix groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

/-- Determinant in the positive component. -/
def pos (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | IsSquare (det g : 𝕜)}
  one_mem' := by simp
  mul_mem' := by
    simp only [mem_ofPred, map_mul, Units.val_mul]
    exact IsSquare.mul
  inv_mem' := by
    simp only [mem_ofPred, map_inv, Units.val_inv_eq_inv_val]
    exact IsSquare.inv

lemma pos_iff {g : GL2 𝕜} : g ∈ pos 𝕜 ↔ IsSquare (det g : 𝕜) := Iff.rfl

lemma pos_real {g : GL2 ℝ} : g ∈ pos ℝ ↔ 0 < (det g : ℝ) := by
  rw [pos_iff]
  refine ⟨fun h ↦ h.nonneg.lt_of_ne (det g).ne_zero.symm, fun h ↦ ?_⟩
  exact ⟨_, (Real.mul_self_sqrt h.le).symm⟩

lemma mem_pos_complex (g : GL2 ℂ) : g ∈ pos ℂ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (det g : ℂ) Nat.zero_lt_two
  exact ⟨z, by rw [← hz, sq]⟩

class Components (𝕜 : Type) [RCLike 𝕜] : Prop where
  clopen_pos : IsClopen (pos 𝕜 : Set (GL2 𝕜))

instance : Components ℝ where
  clopen_pos := by
    have h : Continuous (fun g : GL2 ℝ ↦ (det g : ℝ)) := by fun_prop
    constructor
    · have : (pos ℝ : Set (GL2 ℝ)) = {g | 0 ≤ (det g : ℝ)} :=
        Set.ext fun g ↦ pos_real.trans (lt_iff_le_and_ne.trans
          (and_iff_left (det g).ne_zero.symm))
      rw [this]
      exact isClosed_le continuous_const h
    · rw [show (pos ℝ : Set (GL2 ℝ)) = {g | 0 < (det g : ℝ)} from
        Set.ext fun _ ↦ pos_real]
      exact isOpen_lt continuous_const h

instance : Components ℂ where
  clopen_pos := by
    rw [show (pos ℂ : Set (GL2 ℂ)) = univ from eq_univ_of_forall mem_pos_complex]
    exact isClopen_univ

lemma mat_inv_mul (g : GL2 𝕜) : mat (g⁻¹) * mat g = 1 := by rw [← map_mul]; simp

lemma mat_mul_inv (g : GL2 𝕜) : mat g * mat (g⁻¹) = 1 := by rw [← map_mul]; simp

def orth (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | mat g ∈ Matrix.unitaryGroup (Fin 2) 𝕜}
  one_mem' := by simp
  mul_mem' := by
    simp only [mem_ofPred, map_mul]
    exact fun h k ↦ mul_mem h k
  inv_mem' := by
    simp only [mem_ofPred, Matrix.mem_unitaryGroup_iff]
    intro g h
    have e : mat (g⁻¹) = star (mat g) := left_inv_eq_right_inv (mat_inv_mul g) h
    rw [e, star_star, ← e, mat_inv_mul]

lemma orth_iff {g : GL2 𝕜} : g ∈ orth 𝕜 ↔ mat g * star (mat g) = 1 :=
  Matrix.mem_unitaryGroup_iff

lemma orth_inv {g : GL2 𝕜} (h : g ∈ orth 𝕜) : mat (g⁻¹) = star (mat g) :=
  left_inv_eq_right_inv (mat_inv_mul g) (orth_iff.mp h)

/-- K for Iwasawa on the positive component. -/
def rots (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) := orth 𝕜 ⊓ pos 𝕜

lemma rots_iff {g : GL2 𝕜} : g ∈ rots 𝕜 ↔ g ∈ orth 𝕜 ∧ g ∈ pos 𝕜 := Iff.rfl

def gram (g : GL2 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 := mat g * star (mat g)

lemma orth_gram {g : GL2 𝕜} (h : g ∈ orth 𝕜) : gram g = 1 := orth_iff.mp h

lemma gram_mul (g h : GL2 𝕜) :
    gram (g*h) = mat g * gram h * star (mat g) := by
  simp [gram, mul_assoc]

lemma gram_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    gram (g*k) = gram g := by rw [gram_mul, orth_gram hk, mul_one]; rfl

lemma gram_det (g : GL2 𝕜) : (gram g).det = ((‖(det g : 𝕜)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [gram, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    det_mat, RCLike.ofReal_pow]
  exact RCLike.mul_conj _

lemma gram_00 (g : GL2 𝕜) : gram g 0 0 = ((‖g.a‖ ^ 2 + ‖g.b‖ ^ 2 : ℝ) : 𝕜) := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj]

lemma gram_11 (g : GL2 𝕜) : gram g 1 1 = ((‖g.c‖ ^ 2 + ‖g.d‖ ^ 2 : ℝ) : 𝕜) := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj]

lemma det_norm_pos (g : GL2 𝕜) : 0 < ‖(det g : 𝕜)‖ := norm_pos_iff.mpr (det g).ne_zero

lemma orth_det {g : GL2 𝕜} (h : g ∈ orth 𝕜) : ‖(det g : 𝕜)‖ = 1 := by
  have e := gram_det g
  rw [orth_gram h, Matrix.det_one, ← RCLike.ofReal_one (K := 𝕜), RCLike.ofReal_inj] at e
  nlinarith [det_norm_pos g]

lemma gram_trace (g : GL2 𝕜) :
    (gram g).trace = ((radial g * ‖(det g : 𝕜)‖ : ℝ) : 𝕜) := by
  rw [Matrix.trace_fin_two, gram_00, gram_11, ← RCLike.ofReal_add, radial,
    div_mul_cancel₀ _ (det_norm_pos g).ne']

lemma gram_eq_implies {g h : GL2 𝕜} (e : gram g = gram h) : g⁻¹*h ∈ orth 𝕜 :=
  orth_iff.mpr (show gram (g⁻¹*h) = 1 by rw [gram_mul, ← e, ← gram_mul, inv_mul_cancel,
    orth_gram (one_mem _)])

lemma radial_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    radial (g*k) = radial g := by
  have e := gram_trace (g*k)
  rw [gram_mul_orth g hk, gram_trace, map_mul, Units.val_mul, norm_mul,
    orth_det hk, mul_one, RCLike.ofReal_inj] at e
  exact mul_right_cancel₀ (det_norm_pos g).ne' e.symm

lemma radial_orth_mul (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    radial (k*g) = radial g := by
  have e := gram_trace (k*g)
  rw [gram_mul, Matrix.trace_mul_comm, ← mul_assoc, ← orth_inv hk, mat_inv_mul, one_mul,
    gram_trace, map_mul, Units.val_mul, norm_mul, orth_det hk, one_mul,
    RCLike.ofReal_inj] at e
  exact mul_right_cancel₀ (det_norm_pos g).ne' e.symm

lemma radial_one : radial (1 : GL2 𝕜) = 2 := by norm_num [radial]

lemma depth_mul (g h : GL2 𝕜) : depth (g*h) = depth g + depth h := by
  unfold depth
  rw [map_mul, Units.val_mul, norm_mul, Real.log_mul (det_norm_pos g).ne'
    (det_norm_pos h).ne', mul_add]

lemma depth_orth {g : GL2 𝕜} (h : g ∈ orth 𝕜) : depth g = 0 := by
  simp [depth, orth_det h]

lemma radial_continuous : Continuous (radial (𝕜 := 𝕜)) :=
  Continuous.div (by fun_prop) (by fun_prop) (fun g ↦ (det_norm_pos g).ne')

lemma depth_continuous : Continuous (depth (𝕜 := 𝕜)) :=
  continuous_const.mul (Continuous.log (by fun_prop) (fun g ↦ (det_norm_pos g).ne'))

lemma radial_inv (g : GL2 𝕜) : radial g⁻¹ = radial g := by
  simp only [radial, map_inv, GL2.inv_a, GL2.inv_b, GL2.inv_c, GL2.inv_d, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, norm_neg]
  have := (det_norm_pos g).ne'
  field_simp
  ring

lemma depth_inv (g : GL2 𝕜) : depth g⁻¹ = -depth g := by simp [depth, Real.log_inv]

lemma dim_pos (𝕜 : Type) [RCLike 𝕜] : 0 < dim 𝕜 := by
  unfold dim
  exact_mod_cast Module.finrank_pos

lemma det_norm_eq (g : GL2 𝕜) : ‖(det g : 𝕜)‖ = Real.exp (2 * depth g / dim 𝕜) := by
  rw [depth, show 2 * (dim 𝕜 / 2 * Real.log ‖(det g : 𝕜)‖) / dim 𝕜 =
    Real.log ‖(det g : 𝕜)‖ by have := (dim_pos 𝕜).ne'; field_simp]
  exact (Real.exp_log (det_norm_pos g)).symm

lemma radial_nonneg (g : GL2 𝕜) : 0 ≤ radial g := by unfold radial; positivity

lemma compact_slab (r d : ℝ) : IsCompact {g : GL2 𝕜 | radial g ≤ r ∧ |depth g| ≤ d} := by
  let b := r * Real.exp (2 * d / dim 𝕜)
  let K := {g : Matrix (Fin 2) (Fin 2) 𝕜 | ∀ i j, g i j ∈ Metric.closedBall 0 (Real.sqrt b)}
  have Kc : IsCompact K :=
    isCompact_pi_infinite (fun _ ↦ isCompact_pi_infinite (fun _ ↦ isCompact_closedBall _ _))
  have hk : ∀ g : GL2 𝕜, radial g ≤ r → |depth g| ≤ d → mat g ∈ K := by
    intro g hr hd i j
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ radial g * ‖(det g : 𝕜)‖ := by
        rw [radial, div_mul_cancel₀ _ (det_norm_pos g).ne']
        fin_cases i <;> fin_cases j <;> simp <;> nlinarith
      _ ≤ _ := by
        rw [det_norm_eq]
        unfold b
        have := dim_pos 𝕜
        have := (radial_nonneg g).trans hr
        gcongr
        exact le_trans (le_abs_self _) hd
  apply (GL2.homeomorph.isClosedEmbedding.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (Kc.prod (Kc.image MulOpposite.opHomeomorph.continuous)))).of_isClosed_subset
  · exact (isClosed_le radial_continuous continuous_const).inter
      (isClosed_le depth_continuous.abs continuous_const)
  · rintro g ⟨hr,hd⟩
    refine ⟨hk g hr hd, mat (g⁻¹),
      hk _ (by rwa [radial_inv]) (by rwa [depth_inv, abs_neg]), ?_⟩
    change MulOpposite.op (mat _) = MulOpposite.op (toGL g)⁻¹.val
    rw [← map_inv, val_toGL]

lemma compact_orth : IsCompact (orth 𝕜 : Set (GL2 𝕜)) := by
  apply (compact_slab 2 0).of_isClosed_subset
  · rw [show (orth 𝕜 : Set (GL2 𝕜)) = {g | mat g * star (mat g) = 1}
      from Set.ext fun _ ↦ orth_iff]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro g hg
    have h := radial_mul_orth 1 hg
    rw [one_mul, radial_one] at h
    exact ⟨h.le, by rw [depth_orth hg, abs_zero]⟩

instance [Components 𝕜] : CompactSpace (rots 𝕜) :=
  isCompact_iff_compactSpace.mp (compact_orth.inter_right Components.clopen_pos.1)

lemma orth_diagA (u : 𝕜ˣ) (hu : ‖(u : 𝕜)‖ = 1) : diagA u ∈ orth 𝕜 := by
  rw [orth_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj, hu]

private lemma gram_eigen (g : GL2 𝕜) (h : (gram g).IsHermitian) :
    ∃ k ∈ rots 𝕜,
      gram (k*g) = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
  let u := h.eigenvectorUnitary
  let M : Matrix.GeneralLinearGroup (Fin 2) 𝕜 :=
    ⟨star u.val, u.val, u.2.1, u.2.2⟩
  let k := GL2.ofGL M
  have km : mat k = star u.val := GL2.mat_ofGL M
  have hk : k ∈ orth 𝕜 := by
    rw [orth_iff, km, star_star]
    exact u.2.1
  have eq : gram (k*g) = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [gram_mul, km, star_star,
      ← h.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
  let a := diagA (det k)
  have ha : a ∈ orth 𝕜 := orth_diagA _ (orth_det hk)
  refine ⟨a*k, rots_iff.mpr ⟨mul_mem ha hk, ?_⟩, ?_⟩
  · rw [pos_iff, map_mul, det_diagA, Units.val_mul]
    exact ⟨_, rfl⟩
  · have hc (d : Fin 2 → 𝕜) : mat a * Matrix.diagonal d = Matrix.diagonal d * mat a := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, mul_comm]
    rw [mul_assoc, gram_mul, eq, hc, mul_assoc, orth_iff.mp ha, mul_one]

/-- K-bi-orbit determined by two invariants. -/
lemma kak {g h : GL2 𝕜} (hg : g ∈ pos 𝕜) (hh : h ∈ pos 𝕜)
    (hr : radial g = radial h) (hd : depth g = depth h) :
    ∃ k ∈ rots 𝕜, ∃ l ∈ rots 𝕜, h = k*g*l := by
  have herm (x : GL2 𝕜) : (gram x).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self (mat x)
  have eig : (herm g).eigenvalues = (herm h).eigenvalues := by
    rw [(herm g).eigenvalues_eq_eigenvalues_iff (herm h)]
    simp only [Matrix.charpoly_fin_two, gram_trace, gram_det, det_norm_eq, hr, hd]
  obtain ⟨k,hk,ek⟩ := gram_eigen g (herm g)
  obtain ⟨l,hl,el⟩ := gram_eigen h (herm h)
  rw [eig, ← el] at ek
  exact ⟨l⁻¹*k, mul_mem (inv_mem hl) hk, (k*g)⁻¹*(l*h),
    rots_iff.mpr ⟨gram_eq_implies ek,
      mul_mem (inv_mem (mul_mem hk.2 hg)) (mul_mem hl.2 hh)⟩, by group⟩

/-- Anti-involution for a Gelfand trick. -/
def snap (g : GL2 𝕜) : GL2 𝕜 :=
  ⟨g.d, g.b, g.c, g.a, by rw [mul_comm g.d]; exact g.unit⟩

lemma det_snap (g : GL2 𝕜) : det (snap g) = det g := by
  ext; rw [val_det, val_det]; simp [snap, mul_comm]

lemma radial_snap (g : GL2 𝕜) : radial (snap g) = radial g := by
  rw [radial, det_snap, radial]
  simp only [snap]
  ring

lemma depth_snap (g : GL2 𝕜) : depth (snap g) = depth g := by simp [depth, det_snap]

lemma snap_pos {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : snap g ∈ pos 𝕜 := by
  simpa only [pos_iff, det_snap] using hg

lemma snap_rots {g : GL2 𝕜} (hg : g ∈ rots 𝕜) : snap g ∈ rots 𝕜 := by
  obtain ⟨k,hk,l,hl,e⟩ := kak hg.2 (snap_pos hg.2) (radial_snap g).symm (depth_snap g).symm
  rw [e]
  exact mul_mem (mul_mem hk hg) hl

lemma snap_mul (g h : GL2 𝕜) : snap (g*h) = snap h * snap g := by
  ext <;> simp [snap] <;> ring

lemma snap_involutive : Function.Involutive (snap (𝕜 := 𝕜)) := fun _ ↦ rfl

lemma snap_one : snap (1 : GL2 𝕜) = 1 := rfl

lemma snap_inv (g : GL2 𝕜) : snap g⁻¹ = (snap g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← snap_mul, inv_mul_cancel, snap_one]

lemma snap_continuous : Continuous (snap (𝕜 := 𝕜)) := by
  apply continuous_of_entries
  all_goals try simp only [← snap_inv]
  all_goals dsimp [snap]; fun_prop

end Arch
end OAI.NumberTheory.RankCircuits.LT
