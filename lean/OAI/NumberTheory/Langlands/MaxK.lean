module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Standard maximal compact of local GL

* Determinant modulus is trivial on compact subgroups; diagonals and permutations in K.
* Nonarchimedean maximal compact: membership criteria by entry bounds, identification
  with the integral group, openness & Haar normalization. Surjectivity to residue GL.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Topology

namespace OAI.NumberTheory.Langlands

lemma hom_eq_one_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (f : G →* ℝ) (pos : ∀ g, 0 < f g) (cont : Continuous f)
    (g : G) : f g = 1 := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  have le (a : G) : f a ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pos x)
    rw [← map_mul, one_mul]
    exact hx (Set.mem_univ _)
  exact le_antisymm (le g) (by
    simpa only [← map_mul, inv_mul_cancel, map_one, one_mul] using mul_le_mul_of_nonneg_right (le g⁻¹) (pos g).le)

namespace MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

lemma detNorm_of_mem_maxK [LocalFld K] {g : MGL n K} (h : g ∈ maxK n K) :
    detNorm g = 1 :=
  hom_eq_one_of_compactSpace (detNorm.comp (maxK n K).subtype) (fun _ ↦ detNorm_pos _)
    (continuous_detNorm.comp continuous_subtype_val) ⟨g, h⟩

lemma nu_of_mem_maxK [LocalFld K] {g : MGL n K} (h : g ∈ maxK n K) (s : ℂ) :
    nu s g = 1 := by simp [nu_apply, detNorm_of_mem_maxK h]

lemma norm_det_of_mem_maxK [LocalFld K] {g : MGL n K} (h : g ∈ maxK n K) :
    ‖g.val.det‖ = 1 := by
  have hh := detNorm_of_mem_maxK h
  rw [detNorm_eq_modulus, coe_modulus] at hh
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (absDegree_pos K).ne').mp
    (hh.trans (one_pow _).symm)

lemma rowSize_eq_of_perm (x y : Fin n → K) (w : Equiv.Perm (Fin n))
    (h : ∀ i, ‖x i‖ = ‖y (w i)‖) :
    rowSize x = rowSize y := by
  unfold rowSize
  split
  · simp_rw [h]; exact congrArg _ (Equiv.sum_comp w (fun i ↦ ‖y i‖ ^ 2))
  · apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; rw [h]; exact norm_le_pi_norm y _
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      obtain ⟨j, rfl⟩ := w.surjective i
      rw [← h]; exact norm_le_pi_norm x _

lemma weyl_mem_maxK (w : Equiv.Perm (Fin n)) :
    weyl K w ∈ maxK n K :=
  mem_maxK.mpr fun x ↦ rowSize_eq_of_perm _ _ w
    (fun i ↦ by simp [vecMul, dotProduct, weyl_apply])

lemma long_mem_maxK : long n K ∈ maxK n K := weyl_mem_maxK _

lemma diag_mem_maxK (a : Fin n → Kˣ) :
    diag a ∈ maxK n K ↔ ∀ i, ‖(a i : K)‖ = 1 := by
  rw [mem_maxK]
  constructor
  · intro h i
    have e : Pi.single i 1 ᵥ* (diag a).val = Pi.single i (a i : K) := by
      ext j
      by_cases hj : j = i <;> simp [vecMul_diagonal, hj]
    simpa only [e, rowSize_single, norm_one] using h (Pi.single i 1)
  · intro h x
    exact rowSize_eq_of_perm _ _ 1 (fun i ↦ by simp [vecMul_diagonal, h])

variable [IsUltrametricDist K]

lemma rowSize_eq_norm (x : Fin n → K) : rowSize x = ‖x‖ :=
  ite_eq_right (not_isArch K)

lemma norm_vecMul_le {m p : Type} [Fintype m] [Fintype p] (x : m → K)
    {A : Matrix m p K} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, ‖A i j‖ ≤ C) :
    ‖x ᵥ* A‖ ≤ ‖x‖ * C := by
  have hb : 0 ≤ ‖x‖ * C := mul_nonneg (norm_nonneg _) hC
  rw [pi_norm_le_iff_of_nonneg hb]
  intro j
  unfold vecMul dotProduct
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun i _ ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x _) (h i j) (norm_nonneg _) (norm_nonneg _)

lemma mem_maxK_iff {g : MGL n K} :
    g ∈ maxK n K ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ (∀ i j, ‖g⁻¹.val i j‖ ≤ 1) := by
  refine ⟨fun h ↦ ⟨norm_le_one_of_mem_maxK h,
    norm_le_one_of_mem_maxK ((maxK _ _).inv_mem h)⟩, ?_⟩
  rintro ⟨hg, hg'⟩
  apply mem_maxK.mpr
  intro x
  rw [rowSize_eq_norm, rowSize_eq_norm]
  apply le_antisymm
  · simpa only [mul_one] using norm_vecMul_le x zero_le_one hg
  · simpa only [mul_one, vecMul_vecMul, Units.mul_inv, vecMul_one] using
      norm_vecMul_le (x ᵥ* g.val) zero_le_one hg'

lemma fromIntegers_mem_maxK (g : MGL n (integers K)) :
    fromIntegers n K g ∈ maxK n K := by
  rw [mem_maxK_iff, ← map_inv]
  exact ⟨fun i j ↦ (g.val i j).prop, fun i j ↦ (g⁻¹.val i j).prop⟩

@[simp]
lemma val_fromIntegers_apply (g : MGL n (integers K)) (i j : Fin n) :
    (fromIntegers n K g).val i j = g.val i j := rfl

lemma injective_fromIntegers :
    Function.Injective (fromIntegers n K) := by
  intro g h e
  apply Units.ext; ext i j
  exact congrArg (fun g : MGL n K ↦ g.val i j) e

lemma isOpen_maxK (n : ℕ) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] :

    IsOpen (maxK n K : Set (MGL n K)) := by
  let S : Set (MGL n K) := {g | ∀ i j, g.val i j ∈ integers K}
  have e : (maxK n K : Set (MGL n K)) = S ∩ Inv.inv ⁻¹' S := Set.ext fun _ ↦ mem_maxK_iff
  have hS : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact (integers.isOpen K).preimage (show Continuous (fun g : MGL n K ↦ g.val i j) from by
      fun_prop)
  exact e.symm ▸ hS.inter (hS.preimage continuous_inv)

lemma localHaar_maxK (n : ℕ) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [LocalFld K] [MeasurableSpace K] [BorelSpace K] :
    localHaar n K (maxK n K) = 1 := by
  have h : (interior (maxK n K : Set (MGL n K))).Nonempty := by
    rw [(isOpen_maxK n K).interior_eq]
    exact ⟨1, (maxK n K).one_mem⟩
  rw [localHaar, dite_eq_left h]
  exact Measure.haarMeasure_self

lemma exists_fromIntegers {A : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, ‖A i j‖ ≤ 1) (hd : ‖A.det‖ = 1) :
    ∃ g : MGL n (integers K), (fromIntegers n K g).val = A := by
  let B : Matrix (Fin n) (Fin n) (integers K) :=
    of fun i j ↦ ⟨A i j, h i j⟩
  have hu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, integers.isUnit_iff]
    change ‖(integers K).subtype _‖ = 1
    rw [RingHom.map_det]
    exact hd
  exact ⟨hu.unit, rfl⟩

lemma mem_maxK_iff_det [LocalFld K] {g : MGL n K} :
    g ∈ maxK n K ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := by
  refine ⟨fun h ↦ ⟨norm_le_one_of_mem_maxK h, norm_det_of_mem_maxK h⟩, ?_⟩
  rintro ⟨h, hd⟩
  obtain ⟨b, hb⟩ := exists_fromIntegers h hd
  rw [← Units.ext hb]
  exact fromIntegers_mem_maxK b

lemma range_fromIntegers [LocalFld K] :
    (fromIntegers n K).range = maxK n K := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact fromIntegers_mem_maxK g
  · intro g hg
    obtain ⟨h, hd⟩ := mem_maxK_iff_det.mp hg
    obtain ⟨b, hb⟩ := exists_fromIntegers h hd
    exact ⟨b, Units.ext hb⟩

@[fun_prop]
lemma continuous_fromIntegers : Continuous (fromIntegers n K) := by
  have h : Continuous (fun g : MGL n (integers K) ↦ (fromIntegers n K g).val) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [val_fromIntegers_apply]
    fun_prop
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

variable (n K)

/-- Identification of integral GL with maximal compact. -/
def integersEquiv [LocalFld K] : MGL n (integers K) ≃* maxK n K :=
  MulEquiv.ofBijective ((fromIntegers n K).codRestrict (maxK n K) fromIntegers_mem_maxK)
    ⟨fun _ _ h ↦ injective_fromIntegers (congrArg Subtype.val h), fun g ↦ by
      have h : g.val ∈ (fromIntegers n K).range := by rw [range_fromIntegers]; exact g.prop
      obtain ⟨b, hb⟩ := h
      exact ⟨b, Subtype.ext hb⟩⟩

variable {n K}

@[simp]
lemma coe_integersEquiv [LocalFld K] (g : MGL n (integers K)) :
    (integersEquiv n K g).val = fromIntegers n K g := rfl

@[simp]
lemma coe_integersEquiv_symm_apply [LocalFld K] (g : maxK n K) (i j : Fin n) :
    (((integersEquiv n K).symm g).val i j : K) = g.val.val i j :=
  congrArg (fun x : maxK n K ↦ x.val.val i j) ((integersEquiv n K).apply_symm_apply g)

@[fun_prop]
lemma continuous_integersEquiv [LocalFld K] : Continuous (integersEquiv n K) :=
  continuous_fromIntegers.subtype_mk _

@[fun_prop]
lemma continuous_integersEquiv_symm [LocalFld K] : Continuous (integersEquiv n K).symm := by
  have h : Continuous (fun g : maxK n K ↦ ((integersEquiv n K).symm g).val) := by
    refine continuous_matrix fun i j ↦ ?_
    apply IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def, coe_integersEquiv_symm_apply]
    fun_prop
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

lemma isUnit_of_local_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) [IsLocalHom f] (A : Matrix (Fin n) (Fin n) R)
    (h : IsUnit (f.mapMatrix A)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at *
  rw [← RingHom.map_det] at h
  exact IsLocalHom.map_nonunit _ h

lemma map_surjective_of_local {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (GeneralLinearGroup.map f : MGL n R → MGL n S) := by
  intro g
  choose a ha using fun i j ↦ hf (g.val i j)
  have he : f.mapMatrix (of a) = g.val := Matrix.ext ha
  have hu := isUnit_of_local_map f (of a) (by rw [he]; exact g.isUnit)
  exact ⟨hu.unit, Units.ext he⟩

variable (n K)

/-- Residue homomorphism from maximal compact. -/
def residue [LocalFld K] : maxK n K →* MGL n (resField K) :=
  (GeneralLinearGroup.map (IsLocalRing.residue (integers K))).comp
    (integersEquiv n K).symm.toMonoidHom

lemma residue_surjective [LocalFld K] : Function.Surjective (residue n K) :=
  (map_surjective_of_local (IsLocalRing.residue (integers K)) IsLocalRing.residue_surjective).comp
    (integersEquiv n K).symm.surjective

variable {n K}

lemma residue_apply [LocalFld K] (g : maxK n K) (i j : Fin n) :
    (residue n K g).val i j =
      IsLocalRing.residue (integers K) (((integersEquiv n K).symm g).val i j) := rfl

lemma root_mem_maxK {i j : Fin n} (h : i ≠ j) (x : K) :
    root h x ∈ maxK n K ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hr ↦ ?_, fun hx ↦ ?_⟩
  · simpa [Matrix.transvection, Matrix.one_apply, h] using norm_le_one_of_mem_maxK hr i j
  · have e : fromIntegers n K (root h ⟨x, hx⟩) = root h x := by
      apply Units.ext; ext i j
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single]
      split_ifs <;> simp
    rw [← e]
    exact fromIntegers_mem_maxK _

lemma transpose_mem_maxK_ultra {g : MGL n K} (h : g ∈ maxK n K) :
    g.transpose ∈ maxK n K :=
  mem_maxK_iff.mpr
    ⟨fun i j ↦ (mem_maxK_iff.mp h).1 j i, fun i j ↦ (mem_maxK_iff.mp h).2 j i⟩

end MGL
end OAI.NumberTheory.Langlands
