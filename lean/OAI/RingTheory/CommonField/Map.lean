module

public import OAI.RingTheory.CommonField.Principal
public import OAI.RingTheory.CommonField.Ideal

/-!
# Extension of spans along field embeddings

A field embedding `f` sends the span over `A` to the span of the image over
`A.map f`. For a local coefficient ring `B` in the target field, principality
descends to `B.comap f` because a generator can be chosen in the image of the
original subspace. The generation condition then reduces to membership of ratios.
-/

@[expose] public section

namespace OAI.RingTheory.CommonField

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {A : Subalgebra k K} {B : Subalgebra k L} {M N : Submodule k K} {f : K →ₐ[k] L} {x y : K}

/-! ### Transport -/

lemma mem_imageSubmodule (f : K →ₐ[k] L) (hx : x ∈ M) : f x ∈ M.map f.toLinearMap :=
  Submodule.mem_map.mpr ⟨x, hx, rfl⟩

lemma map_prodSubmodule {ι : Type*} (f : K →ₐ[k] L) (u : Finset ι) (F : ι → Submodule k K) :
    (∏ i ∈ u, F i).map f.toLinearMap = ∏ i ∈ u, (F i).map f.toLinearMap :=
  map_prod (Submodule.mapHom f) F u

lemma map_extendSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (M : Submodule k K) :
    (extendSpan A M).map f.toLinearMap = extendSpan (A.map f) (M.map f.toLinearMap) := by
  rw [extendSpan, extendSpan, Subalgebra.map_toSubmodule, Submodule.map_mul]

lemma map_ringSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (s : Set K) :
    (ringSpan A s).map f.toLinearMap = ringSpan (A.map f) (f '' s) := by
  rw [ringSpan, ringSpan, map_extendSpan, Submodule.map_span, AlgHom.coe_toLinearMap]

lemma map_principalSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (x : K) :
    (principalSpan A x).map f.toLinearMap = principalSpan (A.map f) (f x) := by
  rw [principalSpan, principalSpan, map_ringSpan, Set.image_singleton]

lemma Stable.map (h : Stable A M) (f : K →ₐ[k] L) :
    Stable (A.map f) (M.map f.toLinearMap) := by
  rw [Stable, ← map_extendSpan, h.eq]

lemma UnitSpan.map (h : UnitSpan A M) (f : K →ₐ[k] L) :
    UnitSpan (A.map f) (M.map f.toLinearMap) := by
  rw [UnitSpan, ← map_extendSpan, h.eq, Subalgebra.map_toSubmodule]

lemma Principal.map (h : Principal A M) (f : K →ₐ[k] L) :
    Principal (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, by rw [← map_extendSpan, hx, map_principalSpan]⟩

lemma FinitelyGenerated.map (h : FinitelyGenerated A M) (f : K →ₐ[k] L) :
    FinitelyGenerated (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨f '' s, hs.image _, by rw [← map_extendSpan, hs', map_ringSpan]⟩

lemma map_ne_zeroSubmodule : M.map f.toLinearMap ≠ 0 ↔ M ≠ 0 := by
  rw [Ne, Ne, show (0 : Submodule k L) = Submodule.map f.toLinearMap 0
      from (Submodule.map_bot _).symm,
    (Submodule.map_injective_of_injective (f := f.toLinearMap) f.injective).eq_iff]

/-! ### Extension after transport -/

lemma extendSpan_map_extendSpan (h : A.map f ≤ B) (M : Submodule k K) :
    extendSpan B ((extendSpan A M).map f.toLinearMap) = extendSpan B (M.map f.toLinearMap) := by
  rw [map_extendSpan, extendSpan_trans h]

lemma map_mem_extendSpan (h : A.map f ≤ B) (hx : x ∈ extendSpan A M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h]
  exact mem_extendSpan _ (mem_imageSubmodule f hx)

lemma extendSpan_map_le (h : A.map f ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) ≤ extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h M, ← extendSpan_map_extendSpan h N]
  exact extendSpan_mono B (Submodule.map_mono h')

lemma extendSpan_map_eq (h : A.map f ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) = extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h, h', extendSpan_map_extendSpan h]

lemma extendSpan_map_eq_principalSpan (h : A.map f ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  rw [← extendSpan_map_extendSpan h, h', map_principalSpan, extendSpan_principalSpan h]

lemma extendSpan_map_eq_ringSpan {s : Set K} (h : A.map f ≤ B)
    (h' : extendSpan A M = ringSpan A s) :
    extendSpan B (M.map f.toLinearMap) = ringSpan B (f '' s) := by
  rw [← extendSpan_map_extendSpan h, h', map_ringSpan, extendSpan_ringSpan h]

lemma map_le_preimageSubmodule :
    M.map f.toLinearMap ≤ B.toSubmodule ↔ M ≤ (B.comap f).toSubmodule :=
  Submodule.map_le_iff_le_comap

lemma map_le_toSubmodule (h : A.map f ≤ B) (h' : M ≤ A.toSubmodule) :
    M.map f.toLinearMap ≤ B.toSubmodule :=
  map_le_preimageSubmodule.mpr fun _ hx => (Subalgebra.map_le.mp h) (h' hx)

/-! ### Descent -/

lemma map_mem_principalSpan_iff :
    f x ∈ principalSpan B (f y) ↔ x ∈ principalSpan (B.comap f) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [principalSpan_zero]
  · rw [mem_principalSpan_iff_div_mem ((map_ne_zero f).mpr hy), mem_principalSpan_iff_div_mem hy,
      Subalgebra.mem_comap, map_div₀]

lemma Principal.map_mem_extendSpan_iff (h : Principal (B.comap f) M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) ↔ x ∈ extendSpan (B.comap f) M := by
  obtain ⟨y, hy⟩ := h
  rw [hy, extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl) hy, map_mem_principalSpan_iff]

lemma Principal.extendSpan_map_le_iff (h : Principal (B.comap f) M) :
    extendSpan B (N.map f.toLinearMap) ≤ extendSpan B (M.map f.toLinearMap) ↔
      extendSpan (B.comap f) N ≤ extendSpan (B.comap f) M := by
  constructor
  · intro hle x hx
    exact h.map_mem_extendSpan_iff.mp (hle (map_mem_extendSpan (Subalgebra.map_le.mpr le_rfl) hx))
  · exact extendSpan_map_le (Subalgebra.map_le.mpr le_rfl)

lemma extendSpan_comap_eq_principalSpan_of_mem (hx : x ∈ M) :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    refine extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan _ hx, ?_⟩
    intro y hy
    rw [← map_mem_principalSpan_iff, ← h]
    exact mem_extendSpan _ (mem_imageSubmodule f hy)

/-- Descent of principality to the comap of a local ring. -/
lemma principal_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    Principal (B.comap f) M ↔ Principal B (M.map f.toLinearMap) := by
  constructor
  · intro h
    exact (h.map f).extend (Subalgebra.map_le.mpr le_rfl)
  · intro h
    obtain ⟨y, hy, hy'⟩ := h.exists_mem
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨x, (extendSpan_comap_eq_principalSpan_of_mem hx).mpr hy'⟩

lemma extendSpan_comap_eq_principalSpan_iff [IsLocalRing B] :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    have hp := (principal_comap_iff f B M).mpr ⟨_, h⟩
    ext y
    rw [← hp.map_mem_extendSpan_iff, h, map_mem_principalSpan_iff]

lemma unitSpan_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    UnitSpan (B.comap f) M ↔ UnitSpan B (M.map f.toLinearMap) := by
  rw [UnitSpan, UnitSpan, ← principalSpan_one, extendSpan_comap_eq_principalSpan_iff,
    map_one, principalSpan_one]

/-! ### Ideals -/

section

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]
  (g : F) (f : K →ₐ[k] L) (hg : ∀ x : A, (g x : L) = f x)
include hg

lemma ofIdeal_map_of_embedding (I : Ideal A) :
    ofIdeal (I.map g) = extendSpan B ((ofIdeal I).map f.toLinearMap) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, Submodule.map_coe, AlgHom.coe_toLinearMap, coe_ofIdeal,
    Set.image_image, funext hg]

/-- Mapping an ideal along a restriction of the field embedding amounts to
extending the image of its generating subspace. -/
lemma map_ideal_of_embedding (h : M ≤ A.toSubmodule) :
    (ideal A M).map g = ideal B (M.map f.toLinearMap) := by
  have hle : A.map f ≤ B := Subalgebra.map_le.mpr fun x hx => by
    simpa only [Subalgebra.mem_comap, ← hg ⟨x, hx⟩] using (g ⟨x, hx⟩).prop
  rw [← ofIdeal_inj, ofIdeal_map_of_embedding g f hg, ofIdeal_ideal h,
    extendSpan_map_extendSpan hle, ofIdeal_ideal (map_le_toSubmodule hle h)]

end

end OAI.RingTheory.CommonField
