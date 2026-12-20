module

public import OAI.NumberTheory.RankCircuits.Frames.Basis
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Invariant volume on a determinant band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

namespace Borel
scoped instance : MeasurableSpace (GL n ℝ) := borel _
scoped instance : BorelSpace (GL n ℝ) := ⟨rfl⟩
end Borel
open scoped Borel

theorem openEmbedding_val : IsOpenEmbedding (fun g : GL n ℝ => g.val) :=
  Units.isOpenEmbedding_val

def ambientVec (g : GL n ℝ) : n × n → ℝ := fun i => g.val i.2 i.1

theorem openEmbedding_ambientVec : IsOpenEmbedding (ambientVec (n := n)) := by
  let f : Matrix n n ℝ →ₗ[ℝ] n × n → ℝ :=
    { toFun := Matrix.vec, map_add' := vec_add, map_smul' := vec_smul }
  let e := LinearEquiv.ofBijective f vec_bijective
  exact e.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.comp openEmbedding_val

namespace Borel
scoped instance : SecondCountableTopology (GL n ℝ) :=
  openEmbedding_ambientVec.isInducing.secondCountableTopology

scoped instance : Countable (GL n ℤ) :=
  (show Function.Injective (fun g : GL n ℤ => Matrix.vec g.val) from
    vec_bijective.injective.comp Units.val_injective).countable
end Borel

def abdet (g : GL n ℝ) := |g.val.det|

theorem continuous_abdet : Continuous (abdet (n := n)) :=
  openEmbedding_val.continuous.matrix_det.abs

@[simp] theorem abdet_one : abdet (1 : GL n ℝ) = 1 := by simp [abdet]
theorem abdet_mul (g k : GL n ℝ) : abdet (g*k) = abdet g * abdet k := by
  simp [abdet, det_mul, abs_mul]
@[simp] theorem abdet_star (g : GL n ℝ) : abdet (star g) = abdet g := by
  simp only [abdet, val_star, det_transpose]
@[simp] theorem abdet_inv (g : GL n ℝ) : abdet g⁻¹ = (abdet g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← abdet_mul]; simp)
@[simp] theorem abdet_zg (γ : GL n ℤ) : abdet (zg γ) = 1 := det_zg _

def band : Set (GL n ℝ) := abdet ⁻¹' Set.Icc (1/2) 2

theorem measurable_band : MeasurableSet (band (n := n)) :=
  continuous_abdet.measurable measurableSet_Icc

theorem band_inv {g : GL n ℝ} (hg : g ∈ band) : g⁻¹ ∈ band := by
  change abdet g⁻¹ ∈ Set.Icc _ _
  rw [abdet_inv]
  have p : 0 < abdet g := lt_of_lt_of_le (by norm_num) hg.1
  constructor
  · rw [one_div]
    exact (inv_le_inv₀ (by norm_num) p).mpr hg.2
  · simpa using (inv_le_inv₀ p (by norm_num)).mpr hg.1

def vol : Measure (GL n ℝ) := Measure.comap ambientVec volume

theorem vol_apply (s : Set (GL n ℝ)) : vol s = volume (ambientVec '' s) :=
  openEmbedding_ambientVec.measurableEmbedding.comap_apply _ _

open scoped Kronecker in
theorem vol_preimage {a b : GL n ℝ} (ha : abdet a = 1) (hb : abdet b = 1)
    {s : Set (GL n ℝ)} (hs : MeasurableSet s) :
    vol ((fun x => a*x*b) ⁻¹' s) = vol s := by
  let A := b.valᵀ ⊗ₖ a.val
  have d : |A.det| = 1 := by
    unfold abdet at *
    simp [A,det_kronecker,abs_mul,abs_pow, ha,hb]
  have ne : A.det ≠ 0 := by intro e; simp [e] at d
  let f := toLin' A
  have inj : Function.Injective f :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ne))
  have app x : f (ambientVec x) = ambientVec (a*x*b) := by
    have h := kronecker_mulVec_vec a.val x.val b.valᵀ
    rw [transpose_transpose] at h
    exact h
  have pre : ambientVec '' ((fun x => a*x*b) ⁻¹' s) = f ⁻¹' (ambientVec '' s) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_, hx, (app _).symm⟩
    · rintro ⟨y,hy,e⟩
      obtain ⟨x,rfl⟩ : ∃ x, y = a*x*b := ⟨a⁻¹*y*b⁻¹, by simp [← mul_assoc]⟩
      exact ⟨x,hy,inj ((app x).trans e)⟩
  rw [vol_apply, vol_apply, pre, ← Measure.map_apply
    f.continuous_of_finiteDimensional.measurable
    (openEmbedding_ambientVec.measurableEmbedding.measurableSet_image' hs)]
  unfold f
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi ne, abs_inv,d]
  simp

theorem vol_band_pos : 0 < vol (band (n := n)) := by
  let U := (abdet (n := n)) ⁻¹' Set.Ioo (1/2) 2
  have ne : U.Nonempty := ⟨1, by norm_num [U]⟩
  have op : IsOpen U := isOpen_Ioo.preimage continuous_abdet
  have sub : U ⊆ band := Set.preimage_mono Set.Ioo_subset_Icc_self
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [vol_apply]
  exact (openEmbedding_ambientVec.isOpenMap _ op).measure_pos _ (ne.image _)

theorem vol_norm_le_lt_top (R : ℝ) : vol {g : GL n ℝ | ‖g.val‖ ≤ R} < ⊤ := by
  rw [vol_apply]
  let f : Matrix n n ℝ → n × n → ℝ := fun A i => A i.2 i.1
  have cf : Continuous f := by unfold f; fun_prop
  apply lt_of_le_of_lt (measure_mono _) (((isCompact_closedBall 0 R).image cf).measure_lt_top)
  rintro _ ⟨g,h,rfl⟩
  exact ⟨g.val, by rw [Metric.mem_closedBall, dist_zero_right]; exact h, rfl⟩

end OAI.NumberTheory.RankCircuits.Frames
