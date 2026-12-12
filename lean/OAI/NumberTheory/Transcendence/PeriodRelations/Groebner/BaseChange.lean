module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Degree

/-!
# Field extension of polynomial ideals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

variable {σ τ K L : Type*} [Field K] [Field L]

section Project

variable [Algebra K L] (l : L →ₗ[K] K)

/-- Apply a linear functional to coefficients. -/
def project : MvPolynomial σ L →ₗ[K] MvPolynomial σ K :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap l ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] theorem coeff_project (p : MvPolynomial σ L) (d) :
    AddMonoidAlgebra.coeff (project l p) d = l (AddMonoidAlgebra.coeff p d) := rfl

theorem project_mul (p : MvPolynomial σ K) (q : MvPolynomial σ L) :
    project l (map (algebraMap K L) p * q) = p * project l q := by
  classical
  ext d
  rw [coeff_project, coeff_mul, map_sum, coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_map, ← Algebra.smul_def, map_smul, coeff_project, smul_eq_mul]

@[simp] theorem project_C (c) :
    project (σ := σ) l (C c) = C (l c) := by
  classical
  ext d
  simp [coeff_C, apply_ite l]

theorem support_project (p : MvPolynomial σ L) :
    (project l p).support ⊆ p.support := by
  intro d
  rw [mem_support_iff, mem_support_iff, coeff_project]
  exact mt (fun e => by rw [e, map_zero])

theorem project_bind (x : σ → MvPolynomial τ K) (q : MvPolynomial σ L) :
    project l (bind₁ (fun i => map (algebraMap K L) (x i)) q) =
      bind₁ x (project l q) := by
  induction q using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X q i ih =>
    rw [mul_comm, map_mul, bind₁_X_right, project_mul, ih]
    conv =>
      rhs; arg 2; rw [← map_X (algebraMap K L), project_mul]
    rw [map_mul, bind₁_X_right]

theorem project_mem {I : Ideal (MvPolynomial σ K)} {p : MvPolynomial σ L}
    (hp : p ∈ I.map (map (algebraMap K L))) :
    project l p ∈ I := by
  suffices ∀ q, project l (p * q) ∈ I by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem _ h => obtain ⟨p, hp, rfl⟩ := h; intro q; rw [project_mul]; exact I.mul_mem_right _ hp
  | zero => simp
  | add p q _ _ hp hq =>
    intro z; rw [add_mul, map_add]; exact I.add_mem (hp _) (hq _)
  | smul a p _ hp =>
    intro z; rw [smul_eq_mul, mul_comm a, mul_assoc]; exact hp _

end Project

variable (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) (f : K →+* L)

theorem degree_map (p : MvPolynomial σ K) :
    m.degree (map f p) = m.degree p := by
  apply m.toSyn.injective
  apply le_antisymm <;> apply deg_le_of_valid <;> intro d hd <;> apply m.le_degree
  · exact support_map_subset f p hd
  · rwa [support_map_of_injective p f.injective]

theorem leadingCoeff_map (p : MvPolynomial σ K) :
    m.leadingCoeff (map f p) = f (m.leadingCoeff p) := by
  rw [MonomialOrder.leadingCoeff, degree_map, coeff_map]; rfl

theorem dual_exists (K : Type*) [Field K] [Algebra K L] {c : L} (hc : c ≠ 0) :
    ∃ l : L →ₗ[K] K, l c ≠ 0 := by
  by_contra! h
  let b := Module.Free.chooseBasis K L
  apply hc
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h (b.coord i)

theorem initial_map :
    initial m (I.map (map f)) = initial m I := by
  let := f.toAlgebra
  ext d
  constructor
  · rintro ⟨p, hp, hp0, rfl⟩
    obtain ⟨l, hl⟩ := dual_exists K (mem_support_iff.mp (m.degree_mem_support hp0))
    have hs : m.degree p ∈ (project l p).support := by
      rwa [mem_support_iff, coeff_project]
    refine ⟨_, project_mem l hp, ?_, ?_⟩

    · intro h; simp [h] at hs
    · exact m.toSyn.injective (le_antisymm
        (deg_le_of_valid (fun e he => m.le_degree (support_project l p he))) (m.le_degree hs))
  · rintro ⟨p, hp, hp0, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ hp,
      (map_ne_zero_iff _ (map_injective _ f.injective)).mpr hp0, degree_map ..⟩

theorem standard_map :
    standard m (I.map (map f)) = standard m I := by simp [standard, initial_map]

theorem corners_map :
    corners m (I.map (map f)) = corners m I := by simp [corners, initial_map]

theorem nf_map (p : MvPolynomial σ K) :
    nf m (I.map (map f)) (map f p) = map f (nf m I p) := by
  rw [nf_eq, ← map_sub, support_map_of_injective _ f.injective, standard_map]
  exact ⟨Ideal.mem_map_of_mem _ (sub_nf_mem ..), support_nf ..⟩

theorem row_map (d) :
    row m (I.map (map f)) d = map f (row m I d) := by
  rw [row, row, map_sub, ← nf_map, map_monomial, map_one f]

section
variable [DecidableEq (MvPolynomial σ L)] {m I} {G : Finset (MvPolynomial σ K)}

theorem IsGB.map (h : IsGB m I G) :
    IsGB m (I.map (map f)) (G.image (map f)) where
  mem := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Ideal.mem_map_of_mem _ (h.mem hq)
  ne := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (map_ne_zero_iff _ (map_injective _ f.injective)).mpr (h.ne hq)
  dvd := by
    intro d hd
    rw [initial_map] at hd
    obtain ⟨p, hp, le⟩ := h.dvd hd
    exact ⟨_, Finset.mem_image_of_mem _ hp, by rwa [degree_map]⟩

theorem IsRGB.map (h : IsRGB m I G) :
    IsRGB m (I.map (MvPolynomial.map f)) (G.image (MvPolynomial.map f)) where
  toIsGB := h.toIsGB.map f
  corner := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [corners_map, degree_map]
    exact h.corner hq
  monic := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [MonomialOrder.Monic, leadingCoeff_map, h.monic hq, map_one]
  tail := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [support_map_of_injective _ f.injective, degree_map, standard_map]
    exact h.tail hq

variable (m I)

theorem rgb_map [Finite σ] :
    rgb m (I.map (map f)) = (rgb m I).image (map f) :=
  ((isRGB_rgb m I).map f).eq_rgb.symm

end

theorem project_nf [Algebra K L] (l : L →ₗ[K] K) (q : MvPolynomial σ L) :
    project l (nf m (I.map (map (algebraMap K L))) q) = nf m I (project l q) := by
  symm
  rw [nf_eq, ← map_sub]
  refine ⟨project_mem l (sub_nf_mem ..), fun d hd => ?_⟩
  have h := support_nf _ _ _ (support_project _ _ hd)
  rwa [standard_map] at h

section
variable [Finite σ]

theorem mem_map_iff [Algebra K L] {p : MvPolynomial σ L} :
    p ∈ I.map (map (algebraMap K L)) ↔ ∀ l : L →ₗ[K] K, project l p ∈ I := by
  refine ⟨fun hp l => project_mem l hp, fun h => ?_⟩
  obtain ⟨m, -⟩ := exists_graded σ
  rw [← nf_eq_zero (m := m)]
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hn
  obtain ⟨l, hl⟩ := dual_exists K hn
  rw [← coeff_project, project_nf, nf_eq_zero.mpr (h l), AddMonoidAlgebra.coeff_zero] at hl
  exact hl rfl

theorem comap_map :
    (I.map (map f)).comap (map f) = I := by
  obtain ⟨m, -⟩ := exists_graded σ
  ext p
  rw [Ideal.mem_comap, ← nf_eq_zero (m := m), nf_map,
    map_eq_zero_iff _ (map_injective _ f.injective), nf_eq_zero]

theorem map_mem_map_iff {p} :
    map f p ∈ I.map (map f) ↔ p ∈ I := by
  rw [← Ideal.mem_comap, comap_map]

theorem map_comap_bind [Finite τ] (x : τ → MvPolynomial σ K) :
    (I.comap (bind₁ x)).map (map f) =
      (I.map (map f)).comap (bind₁ (fun i => map f (x i))) := by
  let := f.toAlgebra
  change (I.comap (bind₁ x)).map (map (algebraMap K L)) =
    (I.map (map (algebraMap K L))).comap (bind₁ (fun i => map (algebraMap K L) (x i)))
  ext p
  rw [Ideal.mem_comap, mem_map_iff, mem_map_iff]
  simp only [Ideal.mem_comap, project_bind]

end

theorem map_comap_iff_rgb [Finite σ] (J : Ideal (MvPolynomial σ L)) :
    (J.comap (map f)).map (map f) = J ↔
      ∀ p ∈ rgb m J, ∀ d, AddMonoidAlgebra.coeff p d ∈ Set.range f := by
  classical
  constructor
  · intro he p hp
    rw [← he, rgb_map] at hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    intro d; rw [coeff_map]; exact Set.mem_range_self _
  · intro h
    have g := isRGB_rgb m J
    refine le_antisymm (Ideal.map_comap_le) ?_
    calc
      J = Ideal.span (rgb m J : Set _) := g.span.symm
      _ ≤ _ := Ideal.span_le.mpr fun p hp => by
        obtain ⟨q, rfl⟩ : p ∈ Set.range (map f) := by
          apply (mem_range_map_iff_coeffs_subset ..).mpr
          intro c hc
          obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc
          exact h _ hp _
        exact Ideal.mem_map_of_mem _ (show q ∈ J.comap (map f) from g.mem hp)

section
variable [Algebra K L]
variable {A : Type*} [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]

theorem rel_comap (x : σ → A) :
    (rel L x).comap (map (algebraMap K L)) = rel K x := by
  ext p; rw [Ideal.mem_comap, mem_rel, mem_rel, aeval_map_algebraMap]

theorem rel_eq_of_map [Finite σ] (x : σ → A)
    (h : I.map (map (algebraMap K L)) = rel L x) :
    I = rel K x := by
  rw [← rel_comap (L := L), ← h, comap_map]

omit [IsScalarTower K L A] in
theorem hilbert_baseChange [Finite σ] (x : σ → A)
    (h : (rel K x).map (map (algebraMap K L)) = rel L x) (d : ℕ) :
    hilbert L x d = hilbert K x d := by
  obtain ⟨m, hm⟩ := exists_graded σ
  rw [← (hm.isBasisLe ..).card, ← (hm.isBasisLe ..).card, ← h]
  congr 1
  ext; simp [standard_map]

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
