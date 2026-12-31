module

public import OAI.NumberTheory.Langlands.MaxK
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Local congruence subgroups

The principal congruence subgroups form a decreasing basis of compact open neighborhoods
of the identity. They are normal in the maximal compact. Membership criteria by entries.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology IsLocalRing

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {m : ℕ}

omit [LocalFld K] in
lemma congrK_le_maxK : congrK n K m ≤ maxK n K := by
  rintro g ⟨x, -, rfl⟩
  exact fromIntegers_mem_maxK _

variable (n K)

/-- Reduction map at level `m`. -/
def reduce (m : ℕ) :
    maxK n K →* MGL n (integers K ⧸ (maximalIdeal (integers K) ^ m)) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk _)).comp (integersEquiv n K).symm.toMonoidHom

variable {n K}

lemma reduce_eq_one (x : maxK n K) :
    reduce n K m x = 1 ↔ x.val ∈ congrK n K m := by
  constructor
  · intro h
    exact ⟨(integersEquiv n K).symm x, h,
      congrArg Subtype.val ((integersEquiv n K).apply_symm_apply x)⟩
  · rintro ⟨y, hy, he⟩
    have : x = integersEquiv n K y := Subtype.ext he.symm
    rw [this]

    simp only [reduce, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact hy

lemma ker_reduce : (reduce n K m).ker = (congrK n K m).subgroupOf (maxK n K) :=
  Subgroup.ext reduce_eq_one

instance : ((congrK n K m).subgroupOf (maxK n K)).Normal := by
  rw [← ker_reduce]; infer_instance

lemma reduce_eq (x y : maxK n K) :
    reduce n K m x = reduce n K m y ↔
      ∀ i j, (m : WithTop ℤ) ≤ ord K ((x.val.val - y.val.val) i j) := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  let f := Ideal.Quotient.mk (maximalIdeal (integers K) ^ m)
  change f (((integersEquiv n K).symm x).val i j) = f (((integersEquiv n K).symm y).val i j) ↔ _
  rw [Ideal.Quotient.eq, integers.mem_maximalIdeal_pow]
  simp

lemma mem_congrK {g : MGL n K} :
    g ∈ congrK n K m ↔ g ∈ maxK n K ∧
      ∀ i j, (m : WithTop ℤ) ≤ ord K ((g.val - 1) i j) := by
  by_cases h : g ∈ maxK n K
  · simpa [reduce_eq_one, h] using (reduce_eq (m := m) ⟨g, h⟩ 1)
  · exact iff_of_false (fun hh ↦ h (congrK_le_maxK hh)) (mt And.left h)

lemma mem_congrK_norm {g : MGL n K} :
    g ∈ congrK n K m ↔ g ∈ maxK n K ∧
      ∀ i j, ‖(g.val - 1) i j‖ ≤ ‖(uniformizer K : K)‖ ^ m := by
  rw [mem_congrK]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
  rw [← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord, ordRadius_natCast]

lemma antitone_congrK : Antitone (congrK n K) := by
  intro a b hab g hg
  rw [mem_congrK] at hg ⊢
  exact ⟨hg.1, fun i j ↦ (show (a : WithTop ℤ) ≤ b by exact_mod_cast hab).trans (hg.2 i j)⟩

@[simp]
lemma congrK_zero : congrK n K 0 = maxK n K := by
  refine le_antisymm congrK_le_maxK fun g hg ↦ mem_congrK.mpr ⟨hg, fun i j ↦ ?_⟩
  rw [Nat.cast_zero, ord_nonneg, Matrix.sub_apply]
  exact (integers K).sub_mem (show g.val i j ∈ integers K from norm_le_one_of_mem_maxK hg _ _)
    (norm_le_one_of_mem_maxK (maxK n K).one_mem i j)

lemma conj_mem_congrK {x g : MGL n K} (hx : x ∈ maxK n K) (hg : g ∈ congrK n K m) :
    x * g * x⁻¹ ∈ congrK n K m :=
  Subgroup.Normal.conj_mem (H := (congrK n K m).subgroupOf (maxK n K))
    inferInstance ⟨g, congrK_le_maxK hg⟩ hg ⟨x, hx⟩

lemma exists_congrK (hm : 0 < m) {A : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j, (m : WithTop ℤ) ≤ ord K ((A - 1) i j)) :
    ∃ g ∈ congrK n K m, g.val = A := by
  have hh (i j) : ‖(A - 1) i j‖ < 1 :=
    ord_pos.mp (lt_of_lt_of_le (by exact_mod_cast hm) (h i j))
  let B : Matrix (Fin n) (Fin n) (integers K) :=
    of fun i j ↦ ⟨(A - 1) i j, (hh i j).le⟩
  have hb : (IsLocalRing.residue (integers K)).mapMatrix B = 0 :=
    Matrix.ext fun i j ↦ (residue_eq_zero_iff (B i j)).mpr (integers.mem_maximalIdeal.mpr (hh i j))
  have hu := isUnit_of_local_map (IsLocalRing.residue (integers K)) (B + 1) (by
    rw [map_add, hb, map_one, zero_add]; exact isUnit_one)
  have he : (fromIntegers n K hu.unit).val = A := by
    change (integers K).subtype.mapMatrix (B + 1) = A
    rw [map_add, map_one]
    exact sub_add_cancel A 1
  refine ⟨fromIntegers n K hu.unit, mem_congrK.mpr ⟨fromIntegers_mem_maxK _, ?_⟩, he⟩
  rwa [he]

lemma mem_congrK_pos (hm : 0 < m) {g : MGL n K} :
    g ∈ congrK n K m ↔ ∀ i j, (m : WithTop ℤ) ≤ ord K ((g.val - 1) i j) := by
  refine ⟨fun h ↦ (mem_congrK.mp h).2, fun h ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := exists_congrK hm h
  rwa [← Units.ext he]

lemma eq_one_of_forall_mem_congrK {g : MGL n K} (h : ∀ m, g ∈ congrK n K m) : g = 1 := by
  apply Units.ext; apply sub_eq_zero.mp
  refine Matrix.ext fun i j ↦ norm_le_zero_iff.mp ?_
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_uniformizer_lt_one K)) fun m ↦ (mem_congrK_norm.mp (h m)).2 i j

lemma maxK_le_normalizer_congrK :
    maxK n K ≤ Subgroup.normalizer (congrK n K m : Set (MGL n K)) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer congrK_le_maxK).mp inferInstance

variable (n K m)

lemma isOpen_congrK : IsOpen (congrK n K m : Set (MGL n K)) := by
  have e : (congrK n K m : Set (MGL n K)) = (maxK n K : Set (MGL n K)) ∩
      {g | ∀ i j, (g.val - 1) i j ∈ Metric.closedBall 0 (‖(uniformizer K : K)‖ ^ m)} :=
    Set.ext fun g ↦ by simp [mem_congrK_norm, Metric.mem_closedBall]
  rw [e]
  simp only [Set.ofPred_forall]
  refine (isOpen_maxK n K).inter (isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ ?_)
  exact (IsUltrametricDist.isOpen_closedBall 0 (pow_ne_zero m
      (norm_ne_zero_iff.mpr (uniformizer K).ne_zero))).preimage
    (show Continuous (fun g : MGL n K ↦ (g.val - 1) i j) by fun_prop)

lemma isClosed_congrK : IsClosed (congrK n K m : Set (MGL n K)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_congrK n K m)

lemma isCompact_congrK : IsCompact (congrK n K m : Set (MGL n K)) :=
  (isCompact_maxK n K).of_isClosed_subset (isClosed_congrK n K m) congrK_le_maxK

instance : CompactSpace (congrK n K m) :=
  isCompact_iff_compactSpace.mp (isCompact_congrK n K m)

lemma basis_congrK :
    (𝓝 (1 : MGL n K)).HasBasis (fun _ ↦ True) (fun m ↦ (congrK n K m : Set (MGL n K))) := by
  refine ⟨fun {s} ↦ ?_⟩
  simp only [true_and]
  constructor

  · intro hs
    refine exists_subset_nhds_of_isCompact' ?_ (isCompact_congrK n K) (isClosed_congrK n K)
      (mem_nhdsSet_iff_forall.mpr fun g hg ↦ ?_)
    · exact antitone_congrK.directed_ge
    · rwa [eq_one_of_forall_mem_congrK (Set.mem_iInter.mp hg)]
  · rintro ⟨i, hi⟩
    exact mem_of_superset ((isOpen_congrK n K i).mem_nhds (congrK n K i).one_mem) hi

variable {n K m}

lemma exists_congrK_subset {s : Set (MGL n K)} (hs : s ∈ 𝓝 1) :
    ∃ m, 0 < m ∧ (congrK n K m : Set (MGL n K)) ⊆ s := by
  obtain ⟨m, -, hm⟩ := (basis_congrK n K).mem_iff.mp hs
  exact ⟨m+1, Nat.zero_lt_succ _, fun _ h ↦ hm (antitone_congrK (Nat.le_succ m) h)⟩

lemma root_mem_congrK {i j : Fin n} (h : i ≠ j) (x : K) :
    root h x ∈ congrK n K m ↔ (m : WithTop ℤ) ≤ ord K x := by
  rw [mem_congrK, root_mem_maxK]
  simp only [val_root, Matrix.transvection, add_sub_cancel_left]
  constructor
  · rintro ⟨-, hh⟩; simpa using hh i j
  · intro hx
    refine ⟨ord_nonneg.mp ((show (0 : WithTop ℤ) ≤ m by exact_mod_cast Nat.zero_le m).trans hx),
      fun k l ↦ ?_⟩
    simp only [Matrix.single_apply]
    split
    · exact hx
    · simp

lemma diag_mem_congrK (a : Fin n → Kˣ) :
    diag a ∈ congrK n K m ↔
      ∀ i, ‖(a i : K)‖ = 1 ∧ (m : WithTop ℤ) ≤ ord K ((a i : K) - 1) := by
  rw [mem_congrK, diag_mem_maxK]
  constructor
  · rintro ⟨h, h'⟩ i; exact ⟨h i, by simpa using h' i i⟩
  · intro h
    refine ⟨fun i ↦ (h i).1, fun i j ↦ ?_⟩
    by_cases e : i = j
    · subst j; simpa using (h i).2
    · simp [e]

lemma transpose_mem_congrK {g : MGL n K} (h : g ∈ congrK n K m) :
    g.transpose ∈ congrK n K m := by
  rw [mem_congrK] at h ⊢
  refine ⟨transpose_mem_maxK_ultra h.1, fun i j ↦ ?_⟩
  simpa [Matrix.one_apply, @eq_comm _ j i] using h.2 j i

lemma residue_eq_one (x : maxK n K) :
    residue n K x = 1 ↔ x.val ∈ congrK n K 1 := by
  rw [← reduce_eq_one]
  let p (I : Ideal (integers K)) :=
    GeneralLinearGroup.map (Ideal.Quotient.mk I) ((integersEquiv n K).symm x) = 1
  exact Iff.of_eq (congrArg p (pow_one (maximalIdeal (integers K))).symm)

lemma ker_residue :
    (residue n K).ker = (congrK n K 1).subgroupOf (maxK n K) :=
  Subgroup.ext residue_eq_one

end OAI.NumberTheory.Langlands.MGL
