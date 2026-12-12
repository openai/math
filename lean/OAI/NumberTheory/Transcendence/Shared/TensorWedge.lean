module

public import OAI.NumberTheory.Transcendence.Shared.TensorPower
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Alternating tensors

The array of maximal minors, as an alternating tensor. `twedge` variant takes
a family of tensors as inputs, and flattens the output. Includes tests for a
subspace to be preserved, via an exterior line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox Submodule

variable {R S β ι κ d : Type*} [Fintype β] [DecidableEq β]

/-- Array of maximal minors. -/
def wedge [CommRing R] (v : β → ι → R) (i : β → ι) : R :=
  (Matrix.of fun k l => v k (i l)).det

/-- Flattened wedge of tensors. -/
def twedge [CommRing R] (v : β → (d → ι) → R) :
    (β × d → ι) → R := flatten (wedge v)

section
variable [CommRing R]

theorem wedge_apply (v : β → ι → R) (i : β → ι) :
    wedge v i = (Matrix.of fun k l => v k (i l)).det := rfl

theorem twedge_apply (v : β → (d → ι) → R) (i : β × d → ι) :
    twedge v i = wedge v (curry i) := rfl

theorem wedge_eq_sum (v : β → ι → R) :
    wedge v = ∑ σ : Equiv.Perm β, ((σ.sign : ℤ) : R) • piKVec (v ∘ σ) := by
  ext
  simp [wedge_apply, det_apply', piKVec_apply]

/-- Bundled alternating map. -/
def wedgeAlt : (ι → R) [⋀^β]→ₗ[R] ((β → ι) → R) :=
  MultilinearMap.alternatization piKVecMulti

theorem wedgeAlt_apply (v : β → ι → R) : wedgeAlt v = wedge v := by
  rw [wedgeAlt, MultilinearMap.alternatization_apply, wedge_eq_sum]
  simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  rfl

theorem wedge_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (v : β → ι → R) (f : F) :
    wedge (fun k => f ∘ v k) = f ∘ wedge v := by
  ext
  exact ((RingHomClass.toRingHom f).map_det _).symm

theorem wedge_combination (v : β → ι → R) (C : Matrix β β R) :
    wedge (fun k => ∑ l, C k l • v l) = C.det • wedge v := by
  ext i
  simp only [wedge_apply, Pi.smul_apply, smul_eq_mul, ← det_mul]
  congr 1
  ext
  simp [Matrix.mul_apply]

theorem wedge_mem_span {v w : β → ι → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) :
    wedge v ∈ R ∙ wedge w := by
  choose C hC using fun k => (mem_span_range_iff_exists_fun R).mp (h k)
  rw [← funext hC, mem_span_singleton]
  exact ⟨_, (wedge_combination w (Matrix.of C)).symm⟩

theorem wedge_mem {v : β → ι → R} {V : Submodule R (ι → R)} (hv : ∀ k, v k ∈ V) :
    wedge v ∈ tspace β V := by
  rw [wedge_eq_sum]
  exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (piKVec_mem fun k => hv (σ k))

theorem tmat_mulVec_wedge [Fintype ι] (A : Matrix κ ι R) (v : β → ι → R) :
    tmat β A *ᵥ wedge v = wedge (fun k => A *ᵥ v k) := by
  simp only [wedge_eq_sum, mulVec_sum, mulVec_smul, tmat_mulVec_piKVec]
  rfl

theorem tLie_mulVec_wedge [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (v : β → ι → R) :
    tLie β A *ᵥ wedge v = ∑ k, wedge (update v k (A *ᵥ v k)) := by
  simp only [wedge_eq_sum, mulVec_sum, mulVec_smul, tLie_mulVec_piKVec, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  refine Fintype.sum_equiv σ _ _ (fun k => ?_)
  congr 2
  ext t
  by_cases h : t = k <;> simp [h]

theorem twedge_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (v : β → (d → ι) → R) (f : F) :
    twedge (fun k => f ∘ v k) = f ∘ twedge v := by
  rw [twedge, wedge_map]; rfl

theorem twedge_combination (v : β → (d → ι) → R) (C : Matrix β β R) :
    twedge (fun k => ∑ l, C k l • v l) = C.det • twedge v := by
  rw [twedge, wedge_combination, map_smul, twedge]

theorem twedge_mem_span {v w : β → (d → ι) → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) :
    twedge v ∈ R ∙ twedge w := by
  obtain ⟨a,e⟩ := mem_span_singleton.mp (wedge_mem_span h)
  exact mem_span_singleton.mpr ⟨a, by rw [twedge, twedge, ← e, map_smul]⟩

variable [Fintype d]

theorem twedge_mem {v : β → (d → ι) → R} {V : Submodule R (ι → R)}
    (hv : ∀ k, v k ∈ tspace d V) :
    twedge v ∈ tspace (β × d) V := flatten_mem (wedge_mem hv)

variable [DecidableEq d] [Fintype ι]

theorem tmat_mulVec_twedge (A : Matrix κ ι R) (v : β → (d → ι) → R) :
    tmat (β × d) A *ᵥ twedge v = twedge (fun k => tmat d A *ᵥ v k) := by
  rw [twedge, tmat_mulVec_flatten, tmat_mulVec_wedge, twedge]

theorem tLie_mulVec_twedge [DecidableEq ι] (A : Matrix ι ι R) (v : β → (d → ι) → R) :
    tLie (β × d) A *ᵥ twedge v = ∑ k, twedge (update v k (tLie d A *ᵥ v k)) := by
  rw [twedge, tLie_mulVec_flatten, tLie_mulVec_wedge, map_sum]
  rfl

end

section
variable [Field R]

theorem linearIndependent_of_wedge {v : β → ι → R} (h : wedge v ≠ 0) :
    LinearIndependent R v := by
  rw [← wedgeAlt_apply] at h
  exact of_not_not (fun hn => h (wedgeAlt.map_linearDependent v hn))

theorem wedge_ne_zero [Finite ι] {v : β → ι → R} (h : LinearIndependent R v) :
    wedge v ≠ 0 := by
  let := Fintype.ofFinite ι
  let M := Matrix.of v
  have hr : M.rank = Fintype.card β := M.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp h).symm
  obtain ⟨i,hi⟩ := M.exists_independent_cols hr.ge
  have hdet : wedge v i ≠ 0 := (M.det_submatrix_ne_zero_iff hr id i).mpr ⟨h,hi⟩
  exact fun e => hdet (congrFun e i)

theorem wedge_ne_zero_iff [Finite ι] {v : β → ι → R} :
    wedge v ≠ 0 ↔ LinearIndependent R v := ⟨linearIndependent_of_wedge, wedge_ne_zero⟩

theorem twedge_ne_zero_iff [Finite d] [Finite ι] {v : β → (d → ι) → R} :
    twedge v ≠ 0 ↔ LinearIndependent R v := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff, wedge_ne_zero_iff]

theorem slice_wedge_diag (v : β → ι → R) (i : β → ι) (k l : β) :
    slice k i (wedge v) (i l) = if l = k then wedge v i else 0 := by
  rw [slice_apply]
  split
  · next h => rw [h, update_eq_self]
  · next h =>
    rw [wedge_apply]
    apply det_zero_of_column_eq h
    intro t
    simp [h]

theorem linearIndependent_slice_wedge {v : β → ι → R} {i : β → ι} (h : wedge v i ≠ 0) :
    LinearIndependent R (fun k => slice k i (wedge v)) := by
  rw [Fintype.linearIndependent_iff]
  intro c e l
  have := congrFun e (i l)
  simpa [slice_wedge_diag, h] using this

/-- For a nonzero minor, slices there span exactly what the inputs span. -/
theorem span_slice_wedge {v : β → ι → R} {i : β → ι} (h : wedge v i ≠ 0) :
    span R (Set.range fun k => slice k i (wedge v)) = span R (Set.range v) := by
  have := Module.Finite.span_of_finite R (Set.finite_range v)
  apply Submodule.eq_of_le_of_finrank_eq
  · refine span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact slice_mem k i (wedge_mem fun _ => subset_span (Set.mem_range_self _))
  · rw [finrank_span_eq_card (linearIndependent_slice_wedge h),
      finrank_span_eq_card (linearIndependent_of_wedge (fun e => h (congrFun e i)))]

theorem wedge_mem_iff {v : β → ι → R} (hv : wedge v ≠ 0) {V : Submodule R (ι → R)} :
    wedge v ∈ tspace β V ↔ ∀ k, v k ∈ V := by
  refine ⟨fun h => ?_, wedge_mem⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  suffices span R (Set.range v) ≤ V from fun k => this (subset_span (Set.mem_range_self k))
  rw [← span_slice_wedge hi]
  refine span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  exact slice_mem k i h

theorem wedge_mem_span_iff {v w : β → ι → R} (hv : wedge v ≠ 0) :
    wedge v ∈ R ∙ wedge w ↔ ∀ k, v k ∈ span R (Set.range w) := by
  refine ⟨fun h => (wedge_mem_iff hv).mp ?_, wedge_mem_span⟩
  obtain ⟨c,e⟩ := mem_span_singleton.mp h
  rw [← e]
  exact Submodule.smul_mem _ _ (wedge_mem fun k => subset_span (Set.mem_range_self k))

omit [Fintype β] [DecidableEq β] in
private theorem flatten_mem_span {x y : (β → d → ι) → R} :
    flatten x ∈ R ∙ flatten y ↔ x ∈ R ∙ y := by
  simp only [mem_span_singleton, ← map_smul, EmbeddingLike.apply_eq_iff_eq]

theorem twedge_mem_span_iff {v w : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    twedge v ∈ R ∙ twedge w ↔ ∀ k, v k ∈ span R (Set.range w) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, twedge, flatten_mem_span, wedge_mem_span_iff hv]

end

section
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem slice_piKVec [CommRing R] (k : β) (i : β → ι) (v : β → ι → R) :
    slice k i (piKVec v) = (∏ t ∈ Finset.univ.erase k, v t (i t)) • v k := by
  ext j
  rw [slice_apply, piKVec_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      update_self, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])

theorem slice_tLie_sub_mem [CommRing R] (k : β) (i : β → ι) (A : Matrix ι ι R)
    {V : Submodule R (ι → R)} {x} (hx : x ∈ tspace β V) :
    slice k i (tLie β A *ᵥ x) - A *ᵥ slice k i x ∈ V := by
  induction hx using tspace_induction with
  | zero => simp
  | add _ _ _ _ h h' =>
    rw [mulVec_add, map_add, map_add, mulVec_add, add_sub_add_comm]
    exact V.add_mem h h'
  | smul _ _ _ h =>
    rw [mulVec_smul, map_smul, map_smul, mulVec_smul, ← smul_sub]
    exact V.smul_mem _ h
  | pure v hv =>
    rw [tLie_mulVec_piKVec, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp_rw [slice_piKVec]
    have e : (∏ t ∈ Finset.univ.erase k, update v k (A *ᵥ v k) t (i t)) =
        ∏ t ∈ Finset.univ.erase k, v t (i t) :=
      Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
    rw [e, mulVec_smul, update_self, add_sub_cancel_right]
    refine V.sum_mem (fun l hl => V.smul_mem _ ?_)
    rw [update_of_ne (Finset.mem_erase.mp hl).1.symm]
    exact hv k

variable [Field R]

/-- Detect Lie stability via the wedge line. -/
theorem tLie_wedge_mem_iff (A : Matrix ι ι R) {v : β → ι → R} (hv : wedge v ≠ 0) :
    tLie β A *ᵥ wedge v ∈ R ∙ wedge v ↔
    ∀ x ∈ span R (Set.range v), A *ᵥ x ∈ span R (Set.range v) := by
  let V := span R (Set.range v)
  have hm : ∀ k, v k ∈ V := fun k => subset_span (Set.mem_range_self k)
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    suffices span R (Set.range v) ≤ V.comap A.mulVecLin from fun _ hx => this hx
    rw [← span_slice_wedge hi]
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨a,e⟩ := mem_span_singleton.mp h
    have h' : tLie β A *ᵥ wedge v ∈ tspace β V := e ▸ Submodule.smul_mem _ _ (wedge_mem hm)
    have := V.sub_mem (slice_mem k i h') (slice_tLie_sub_mem k i A (wedge_mem hm))
    rw [sub_sub_cancel] at this
    exact this
  · intro h
    rw [tLie_mulVec_wedge]
    refine Submodule.sum_mem _ fun k _ => wedge_mem_span fun t => ?_
    rcases eq_or_ne t k with rfl | ht
    · rw [update_self]; exact h _ (hm t)
    · rw [update_of_ne ht]; exact hm t

theorem tmat_wedge_mem_iff {A : Matrix ι ι R} (ha : IsUnit A) {v : β → ι → R}
    (hv : wedge v ≠ 0) :
    tmat β A *ᵥ wedge v ∈ R ∙ wedge v ↔
    ∀ x ∈ span R (Set.range v), A *ᵥ x ∈ span R (Set.range v) := by
  have hw : tmat β A *ᵥ wedge v ≠ 0 := by
    have hinj := mulVec_injective_of_isUnit (isUnit_tmat (d := β) ha)
    exact fun e => hv (hinj (by rw [e,mulVec_zero]))
  rw [tmat_mulVec_wedge] at hw ⊢
  rw [wedge_mem_span_iff hw]
  change _ ↔ span R (Set.range v) ≤ (span R (Set.range v)).comap A.mulVecLin
  rw [span_le, Set.range_subset_iff]
  rfl

variable [Fintype d] [DecidableEq d]

theorem tLie_twedge_mem_iff (A : Matrix ι ι R) {v : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    tLie (β × d) A *ᵥ twedge v ∈ R ∙ twedge v ↔
    ∀ x ∈ span R (Set.range v), tLie d A *ᵥ x ∈ span R (Set.range v) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, tLie_mulVec_flatten, flatten_mem_span, tLie_wedge_mem_iff _ hv]

theorem tmat_twedge_mem_iff {A : Matrix ι ι R} (ha : IsUnit A)
    {v : β → (d → ι) → R} (hv : twedge v ≠ 0) :
    tmat (β × d) A *ᵥ twedge v ∈ R ∙ twedge v ↔
    ∀ x ∈ span R (Set.range v), tmat d A *ᵥ x ∈ span R (Set.range v) := by
  simp only [twedge, EmbeddingLike.map_ne_zero_iff] at hv
  rw [twedge, tmat_mulVec_flatten, flatten_mem_span, tmat_wedge_mem_iff (isUnit_tmat ha) hv]

end

section
variable [Field R]

/-- Linear map adjoining a tensor to a family of tensors, wedging, and flattening.
Its kernel is the span of the family if independent. -/
def detector (v : β → (d → ι) → R) :
    ((d → ι) → R) →ₗ[R] ((Option β × d → ι) → R) :=
  flatten.toLinearMap.comp
    (wedgeAlt.toMultilinearMap.toLinearMap (Option.elim' 0 v) none)

theorem detector_apply (v : β → (d → ι) → R) (x : (d → ι) → R) :
    detector v x = twedge (Option.elim' x v) := by
  change flatten (wedgeAlt (update (Option.elim' 0 v) none x)) = _
  rw [wedgeAlt_apply, show update (Option.elim' 0 v) none x = Option.elim' x v by
      funext k; cases k <;> simp, twedge]

theorem ker_detector [Finite d] [Finite ι]
    {v : β → (d → ι) → R} (h : LinearIndependent R v) :
    (detector v).ker = span R (Set.range v) := by
  ext x
  rw [LinearMap.mem_ker, detector_apply]
  apply not_iff_not.mp
  rw [← ne_eq, twedge_ne_zero_iff, linearIndependent_option]
  exact and_iff_right h

variable [Fintype d]

theorem detector_mem {v : β → (d → ι) → R} {V : Submodule R (ι → R)}
    (hv : ∀ k, v k ∈ tspace d V) {x} (hx : x ∈ tspace d V) :
    detector v x ∈ tspace (Option β × d) V := by
  rw [detector_apply]
  apply twedge_mem
  rintro (_|k)
  · exact hx
  · exact hv k

omit [Fintype d] in
theorem detector_mem_span {v w : β → (d → ι) → R}
    (h : ∀ k, v k ∈ span R (Set.range w)) (x : (d → ι) → R) :
    detector v x ∈ R ∙ detector w x := by
  rw [detector_apply, detector_apply]
  apply twedge_mem_span
  rintro (_|k)
  · exact subset_span ⟨none,rfl⟩
  · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩) (h k)

theorem tmat_mulVec_detector [DecidableEq d] [Fintype ι]
    (A : Matrix κ ι R) (v : β → (d → ι) → R) (x : (d → ι) → R) :
    tmat (Option β × d) A *ᵥ detector v x =
      detector (fun k => tmat d A *ᵥ v k) (tmat d A *ᵥ x) := by
  rw [detector_apply, tmat_mulVec_twedge, detector_apply]
  congr 1
  funext k; cases k <;> rfl

end

end OAI.NumberTheory.Transcendence.TPower
