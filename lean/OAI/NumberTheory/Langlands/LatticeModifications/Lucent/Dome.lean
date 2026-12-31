module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Venue
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
# Coordinates for display of spectra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open Crystal MeasureTheory
open scoped Pointwise
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)}

lemma packetMeas (Q : Aperture ι) (u a) : MeasurableSet (Q.packet u a) :=
  (isCompact_singleton.add (Q.compact.smul a)).measurableSet

lemma packetAdd (Q : Aperture ι) (u v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q.packet u a + Q.packet v b = Q.packet (u+v) (a+b) := by
  unfold Aperture.packet
  rw [Q.convex.add_smul ha hb, ← singleton_add_singleton, add_add_add_comm]

lemma simplexAdd {A B : ℝ} (z : ι → ℝ) :
    simplex z A + simplex z B ⊆ simplex z (A+B) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨add_nonneg hx.1 hy.1, (dotProduct_add ..).trans_lt (add_lt_add hx.2 hy.2)⟩

namespace Venue
variable (o : Venue K)

def canvas : (ι → ℝ) ≃L[ℝ] (ι → ℝ) where
  toFun x i := o.z i * x i
  invFun x i := (o.z i)⁻¹ * x i
  left_inv x := funext fun i => inv_mul_cancel_left₀ (o.pos i).ne' _
  right_inv x := funext fun i => mul_inv_cancel_left₀ (o.pos i).ne' _
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma preSimplex (B : ℝ) : o.canvas ⁻¹' simplex 1 B = simplex o.z B := by
  ext x
  rw [mem_preimage, mem_simplex, mem_simplex, one_dotProduct]
  refine and_congr (forall_congr' ?_) Iff.rfl

  intro i
  exact mul_nonneg_iff_of_pos_left (o.pos i)

lemma determinant : 0 < ∏ i, o.z i := Finset.prod_pos fun i _ => o.pos i

lemma mapVolume : volume.map o.canvas = ENNReal.ofReal (∏ i, o.z i)⁻¹ • volume := by
  classical
  rw [show ⇑o.canvas = ⇑(Matrix.toLin' (Matrix.diagonal o.z)) by
        funext x i; rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]; rfl,
    Real.map_matrix_volume_pi_eq_smul_volume_pi, Matrix.det_diagonal,
    abs_of_pos (inv_pos.mpr o.determinant)]
  rw [Matrix.det_diagonal]; exact o.determinant.ne'

lemma preVolume {s} (hs : MeasurableSet s) :
    volume (o.canvas ⁻¹' s) = ENNReal.ofReal (∏ i, o.z i)⁻¹ * volume s := by
  rw [← Measure.map_apply o.canvas.continuous.measurable hs, o.mapVolume, Measure.smul_apply,
    smul_eq_mul]

def shape (Q : Aperture ι) : Aperture ι where
  q := o.canvas '' Q.q
  compact := Q.compact.image o.canvas.continuous
  convex := Q.convex.linear_image o.canvas.toLinearEquiv.toLinearMap
  vol_pos := by
    have h := congrArg ENNReal.toReal
      (o.preVolume (Q.compact.image o.canvas.continuous).measurableSet)
    rw [preimage_image_eq _ o.canvas.injective, ENNReal.toReal_mul] at h
    exact pos_of_mul_pos_right (Q.vol_pos.trans_eq h) ENNReal.toReal_nonneg
  zero_mem := ⟨_, Q.zero_mem, map_zero _⟩

lemma preShape (Q : Aperture ι) (x a) :
    o.canvas ⁻¹' (o.shape Q).packet x a = Q.packet (o.canvas.symm x) a := by
  symm
  rw [← preimage_image_eq (Q.packet _ _) o.canvas.injective]

  rw [Aperture.packet, image_add, image_smul_set, image_singleton,
    ContinuousLinearEquiv.apply_symm_apply]; rfl

lemma shape_fits {Q : Aperture ι} {x a B}
    (h : (o.shape Q).packet x a ⊆ interior (simplex 1 B)) :
    Q.packet (o.canvas.symm x) a ⊆ interior (simplex o.z B) := by
  rw [← o.preShape, ← o.preSimplex]
  exact (preimage_mono h).trans_eq (o.canvas.toHomeomorph.preimage_interior _)

lemma preMeas {s} (hs : MeasurableSet s) : MeasurableSet (o.canvas ⁻¹' s) :=
  hs.preimage o.canvas.continuous.measurable
end Venue

variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}

structure Dome (S : Spectrum a ι) (o : Venue K) (B c : ℝ) : Prop where
  B_pos : 0 < B
  pos : 0 < c
  μ : S.μ = ENNReal.ofReal c • volume.restrict (simplex o.z B)

namespace Dome
variable {S : Spectrum a ι} {o : Venue K} {B c : ℝ} (d : Dome S o B c)

include d in
lemma volume_pre {s} (hs : MeasurableSet s) :
    S.μ (o.canvas ⁻¹' s) =
      ENNReal.ofReal (c / (∏ i, o.z i) * volume.real (s ∩ simplex 1 B)) := by
  have h : volume (s ∩ simplex (1 : ι → ℝ) B) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt
      ((volume_simplex (fun _ => zero_lt_one) B).trans_lt ENNReal.ofReal_lt_top)
  rw [d.μ, Measure.smul_apply, Measure.restrict_apply (o.preMeas hs),
    ← o.preSimplex, ← preimage_inter, o.preVolume (hs.inter (measurableSet_simplex _ _)),
    smul_eq_mul, div_eq_mul_inv, mul_assoc, ENNReal.ofReal_mul d.pos.le,
    ENNReal.ofReal_mul (inv_pos.mpr o.determinant).le, measureReal_def, ENNReal.ofReal_toReal h.ne]

def screen : Screen ι X where
  B := B
  B_pos := d.B_pos
  u := c / ∏ i, o.z i
  u_pos := div_pos d.pos o.determinant
  mask s := S.mask (o.canvas ⁻¹' s)

  eGap hs ht := by
    rw [S.eGap_mask (o.preMeas hs) (o.preMeas ht), ← preimage_sdiff,
      d.volume_pre (hs.diff ht)]

lemma lo : d.screen.lo = S.plane 0 0 := S.mask_empty
lemma hi : d.screen.hi = S.plane 0 1 := S.mask_univ

lemma mask (s) : d.screen.mask s = S.mask (o.canvas ⁻¹' s) := rfl

lemma cost (x) {s} (hs : MeasurableSet s) :
    d.screen.cost x s = S.cost x (o.canvas ⁻¹' s) := by
  have hu : S.μ.real (o.canvas ⁻¹' s) = d.screen.size s := by
    rw [measureReal_def, d.volume_pre hs]
    exact ENNReal.toReal_ofReal (d.screen.size_nonneg _)
  rw [Spectrum.cost, hu]
  rfl

end Dome

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
