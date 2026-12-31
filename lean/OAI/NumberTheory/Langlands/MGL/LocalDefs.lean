module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.Blocks.Volume
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Local GL

Definitions shared by archimedean, nonarchimedean and adelic representation theory.

* `detNorm`, `nu` (re-export): the modulus of the determinant, and its complex powers.
* `maxK`: standard maximal compact (row isometries of sup / Euclidean norm).
* `congrK` (nonarchimedean): principal congruence subgroups.
* `localHaar`: a Haar measure normalized by `vol(maxK)=1` for nonarchimedean fields.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Topology

namespace OAI.NumberTheory.Langlands.MGL

variable (n : ℕ) (K : Type) [NontriviallyNormedField K]

instance instUnitVol [LocalFld K] : UnitVol K where
  uvol :=
    { toFun := fun x => modulus K (x : K)
      map_one' := by simp
      map_mul' x y := by simp }
  uvol_pos x := by
    change 0 < (modulus K (x : K) : ℝ)
    rw [coe_modulus]
    exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
  continuous_uvol := NNReal.continuous_coe.comp <| (continuous_modulus K).comp Units.continuous_val

variable {n K} in
lemma uvol_eq_modulus [LocalFld K] (x : Kˣ) :
    uvol x = (modulus K (x : K) : ℝ) := rfl

variable {n K} in
lemma detNorm_eq_modulus [LocalFld K] (g : MGL n K) :
    detNorm g = (modulus K g.val.det : ℝ) := rfl

open Classical in
/-- Sup (nonarchimedean) or Euclidean (archimedean) norm. -/
def rowSize {K : Type} [NontriviallyNormedField K] {n : ℕ} (x : Fin n → K) : ℝ :=
  if IsArch K then Real.sqrt (∑ i, ‖x i‖ ^ 2) else ‖x‖

/-- The standard maximal compact, characterized as isometries on row vectors. -/
def maxK : Subgroup (MGL n K) where
  carrier := {g | ∀ x : Fin n → K, rowSize (x ᵥ* g.val) = rowSize x}
  one_mem' x := by simp
  mul_mem' {g h} hg hh x := by rw [Units.val_mul, ← vecMul_vecMul, hh, hg]
  inv_mem' {g} hg x := by
    rw [← hg (x ᵥ* g⁻¹.val), vecMul_vecMul, Units.inv_mul, vecMul_one]

variable {n K} in
theorem mem_maxK {g : MGL n K} :
    g ∈ maxK n K ↔ ∀ x, rowSize (x ᵥ* g.val) = rowSize x := Iff.rfl


section compact

variable {n K}

@[fun_prop]
theorem continuous_rowSize : Continuous (rowSize : (Fin n → K) → ℝ) := by
  by_cases h : IsArch K
  · unfold rowSize; simp only [ite_eq_left h]; fun_prop
  · unfold rowSize; simp only [ite_eq_right h]; fun_prop

theorem norm_le_rowSize (x : Fin n → K) (i : Fin n) : ‖x i‖ ≤ rowSize x := by
  unfold rowSize
  split
  · apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · exact norm_le_pi_norm x i

@[simp]
theorem rowSize_single (i : Fin n) (x : K) :
    rowSize (Pi.single i x) = ‖x‖ := by
  unfold rowSize; split
  · rw [Finset.sum_eq_single i]; simp
    · intro j _ h; simp [h]
    · simp
  · rw [Pi.norm_single]

theorem norm_le_one_of_mem_maxK {g : MGL n K}
    (hg : g ∈ maxK n K) (i j : Fin n) : ‖g.val i j‖ ≤ 1 := by
  have e := mem_maxK.mp hg (Pi.single i 1)
  rw [single_vecMul, one_smul, rowSize_single, norm_one] at e
  exact (norm_le_rowSize (g.val.row i) j).trans e.le

variable (n K)

theorem isClosed_maxK : IsClosed (maxK n K : Set (MGL n K)) := by
  change IsClosed {g : MGL n K | ∀ x, rowSize (x ᵥ* g.val) = rowSize x}
  rw [Set.ofPred_forall]
  refine isClosed_iInter (fun x ↦ isClosed_eq ?_ continuous_const)
  fun_prop

theorem isCompact_maxK [LocalFld K] : IsCompact (maxK n K : Set (MGL n K)) := by
  let S : Set (Matrix (Fin n) (Fin n) K) := {A | ∀ i j, A i j ∈ Metric.closedBall 0 1}
  have hS : IsCompact S :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_closedBall ..
  have hpre : IsCompact ((Units.embedProduct _) ⁻¹'
      (S ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' S))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hS.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage hS))
  apply hpre.of_isClosed_subset (isClosed_maxK n K)
  have hmem {g : MGL n K} (hg : g ∈ maxK n K) : g.val ∈ S :=
    fun i j ↦ by simpa [Metric.mem_closedBall] using norm_le_one_of_mem_maxK hg i j
  exact fun g hg ↦ ⟨hmem hg, hmem ((maxK n K).inv_mem hg)⟩

instance [LocalFld K] : CompactSpace (maxK n K) :=
  isCompact_iff_compactSpace.mp (isCompact_maxK n K)

end compact

section finite

variable [IsUltrametricDist K]

/-- Inclusion from the general linear group over the ring of integers. -/
def fromIntegers : MGL n (integers K) →* MGL n K :=
  GeneralLinearGroup.map (integers K).subtype

/-- Principal congruence condition modulo the ideal `I`. -/
def congrIdeal (I : Ideal (integers K)) : Subgroup (MGL n K) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker.map (fromIntegers n K)

/-- Principal congruence subgroup at the `i`th power of the maximal ideal.
At level 0 this is all of `maxK`. -/
def congrK (i : ℕ) : Subgroup (MGL n K) :=
  congrIdeal n K ((IsLocalRing.maximalIdeal (integers K)) ^ i)

end finite

section haar

variable [LocalFld K] [MeasurableSpace K] [BorelSpace K]

open Classical in
/-- Haar measure, normalized to give `maxK` volume one when this has interior. -/
def localHaar : Measure (MGL n K) :=
  if h : (interior (maxK n K : Set (MGL n K))).Nonempty then
    Measure.haarMeasure ⟨⟨_, isCompact_maxK n K⟩, h⟩
  else Measure.haar

instance : Measure.IsHaarMeasure (localHaar n K) := by
  unfold localHaar; split <;> infer_instance

end haar

end OAI.NumberTheory.Langlands.MGL
