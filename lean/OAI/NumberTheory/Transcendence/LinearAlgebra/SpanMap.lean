module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The span of an image

* `Submodule.spanMap`: send a submodule through a semilinear map and
  take the span. Like `map`, left adjoint to `comap`, but without
  surjectivity of the ring hom.
* In particular, extending scalars on subspaces under a
  `OAI.NumberTheory.Transcendence.IsBC` map.
-/

@[expose] public section
noncomputable section

namespace Submodule

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}

/-- Span of the image of a submodule by a semilinear map. -/
def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)

lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩

lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff

lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap

variable (f : M →ₛₗ[σ] N)

lemma spanMap_eq_map [RingHomSurjective σ] (p : Submodule R M) :
    p.spanMap f = p.map f :=
  eq_of_forall_ge_iff fun _ => by rw [spanMap_le_iff_le_comap, map_le_iff_le_comap]

lemma spanMap_id (p : Submodule R M) : p.spanMap LinearMap.id = p := by
  rw [spanMap_eq_map, map_id]

lemma spanMap_mono : Monotone (spanMap f) :=
  (gc_spanMap_comap f).monotone_l

@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot

lemma spanMap_sup (p q : Submodule R M) :
    (p ⊔ q).spanMap f = p.spanMap f ⊔ q.spanMap f :=
  (gc_spanMap_comap f).l_sup

lemma spanMap_iSup {ι : Sort*} (p : ι → Submodule R M) :
    (⨆ i, p i).spanMap f = ⨆ i, (p i).spanMap f :=
  (gc_spanMap_comap f).l_iSup

lemma spanMap_top :
    spanMap f ⊤ = span S (Set.range f) := by
  exact congrArg (span S) (Set.image_univ (f := f))

lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl

lemma spanMap_span_range {ι : Sort*} (v : ι → M) :
    (span R (Set.range v)).spanMap f = span S (Set.range (f ∘ v)) := by
  rw [spanMap_span, Set.range_comp]

lemma spanMap_spanMap {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P)
    (p : Submodule R M) :
    (p.spanMap f).spanMap g = p.spanMap (g.comp f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, spanMap_le_iff_le_comap, spanMap_le_iff_le_comap]
    rfl

variable {f}

lemma spanMap_map
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'}
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule R M) :
    (p.map a).spanMap g = (p.spanMap f).map a' := by
  rw [← spanMap_eq_map, ← spanMap_eq_map a', spanMap_spanMap, spanMap_spanMap]
  rw [show a'.comp f = g.comp a from LinearMap.ext hs]

end Submodule

namespace OAI.NumberTheory.Transcendence.IsBC

open Function Submodule
open scoped TensorProduct

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}

lemma spanMap_top (h : IsBC σ f) :
    Submodule.spanMap f ⊤ = ⊤ := by
  rw [Submodule.spanMap_top, h.span_range]

variable [Algebra R S] {f : M → N}

lemma _root_.Submodule.baseChange_eq_spanMap (p : Submodule R M) :
    p.baseChange S = p.spanMap (IsBC.tensor R S M).linearMap :=
  baseChange_eq_span S p

lemma map_baseChange (h : IsBC (algebraMap R S) f) (p : Submodule R M) :
    (p.baseChange S).map h.equiv.toLinearMap = p.spanMap h.linearMap := by
  rw [baseChange_eq_spanMap, ← spanMap_eq_map, spanMap_spanMap]
  congr 1
  exact LinearMap.ext h.equiv_apply

/-- Extract a component along a linear form on the coefficient extension. -/
def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom

lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl

lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x

/-- Reconstruction from coefficient components (any sufficiently large
finite set of basis indices suffices). -/
lemma sum_extract (h : IsBC (algebraMap R S) f)
    {ι : Type*} (b : Module.Basis ι R S) (y : N) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      (∑ i ∈ u, b i • f (h.extract (b.coord i) y)) = y := by
  classical
  induction y using h.induction with
  | smul s x =>
    refine ⟨(b.repr s).support, fun u hu => ?_⟩
    simp only [extract_smul_apply, h.map_smul, smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def,
      ← Finset.sum_smul]
    have hs : (∑ i ∈ (b.repr s).support, (b.coord i s) • b i) = s :=
      b.linearCombination_repr s
    rw [← Finset.sum_subset hu, hs]
    intro i _ hi
    change (b.repr s i) • b i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  | add y z ih jh =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := jh
    refine ⟨t ∪ t', fun u hu => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [_root_.map_add, h.map_add, smul_add, Finset.sum_add_distrib, ht u h₁, ht' u h₂]

lemma extract_natural (h : IsBC (algebraMap R S) f)
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' → N'} (h' : IsBC (algebraMap R S) g)
    {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'} (hs : ∀ x, a' (f x) = g (a x))
    (l : S →ₗ[R] R) (y : N) :
    h'.extract l (a' y) = a (h.extract l y) := by
  induction y using h.induction with
  | smul s x => rw [_root_.map_smul, hs, extract_smul_apply, extract_smul_apply,
      _root_.map_smul]
  | add _ _ ih jh => simp only [_root_.map_add, ih, jh]

variable {f : M →ₛₗ[algebraMap R S] N}

lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _

lemma mem_spanMap_iff [Module.Free R S] (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} :
    y ∈ p.spanMap f ↔ ∀ l : S →ₗ[R] R, h.extract l y ∈ p := by
  refine ⟨fun hy => h.extract_mem hy, fun hx => ?_⟩
  obtain ⟨t, ht⟩ := h.sum_extract (Module.Free.chooseBasis R S) y
  rw [← ht t le_rfl]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_spanMap_of_mem _ (hx _))

end

section

variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}

lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex

lemma comap_spanMap (h : IsBC σ f) (p : Submodule K M) :
    (p.spanMap f).comap f = p := by
  ext; rw [mem_comap, h.apply_mem_spanMap_iff]

lemma spanMap_injective (h : IsBC σ f) : Injective (spanMap f) :=
  LeftInverse.injective h.comap_spanMap

lemma spanMap_le_spanMap_iff (h : IsBC σ f) {p q : Submodule K M} :
    p.spanMap f ≤ q.spanMap f ↔ p ≤ q := by
  rw [spanMap_le_iff_le_comap, h.comap_spanMap]

lemma field_injective {f : M → N} (h : IsBC σ f) : Injective f := by
  have h' : IsBC σ h.linearMap := h
  rw [show f = (h.linearMap : M → N) from rfl, injective_iff_map_eq_zero]
  intro x hx
  rw [← mem_bot K, ← h'.apply_mem_spanMap_iff, hx]
  exact Submodule.zero_mem _

lemma spanMap_inf (h : IsBC σ f) (p q : Submodule K M) :
    (p ⊓ q).spanMap f = p.spanMap f ⊓ q.spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_inf, forall_and]

lemma spanMap_iInf (h : IsBC σ f) {ι : Sort*} (p : ι → Submodule K M) :
    (⨅ i, p i).spanMap f = ⨅ i, (p i).spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_iInf]
  exact forall_comm

variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}

lemma spanMap_comap (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule K M') :
    (p.comap a).spanMap f = (p.spanMap g).comap a' := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, h'.mem_spanMap_iff, mem_comap,
    h.extract_natural h' hs]

lemma spanMap_range (h : IsBC σ f)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.range a).spanMap g = LinearMap.range a' := by
  rw [← Submodule.map_top, spanMap_map hs, h.spanMap_top, Submodule.map_top]

lemma spanMap_ker (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.ker a).spanMap f = LinearMap.ker a' := by
  rw [← comap_bot, h.spanMap_comap h' hs, spanMap_bot, comap_bot]

lemma restrict_iff_spanMap (h : IsBC σ f) {p : Submodule K M} {q : Submodule L N}
    (hf : ∀ x ∈ p, f x ∈ q) :
    IsBC σ (f.restrict hf) ↔ p.spanMap f = q := by
  constructor
  · intro h'
    simpa only [range_subtype] using
      h'.spanMap_range (g := f) (a := p.subtype) (a' := q.subtype) (fun _ => rfl)
  rintro rfl
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := p))
  apply of_lift_unique
  intro P _ _ g
  let u := (h.lift (g.comp r)).comp (p.spanMap f).subtype
  have hu (x : p) : u (f.restrict hf x) = g x := by
    change h.lift (g.comp r) (f x) = _
    rw [lift_apply]
    change g ((r.comp p.subtype) x) = _
    rw [hr]
    rfl
  refine ⟨u, hu, fun v hv => ?_⟩
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (hv ⟨x, hx⟩).trans (hu ⟨x, hx⟩).symm
  | zero => exact (_root_.map_zero v).trans (_root_.map_zero u).symm
  | add x y hx hy ih jh =>
    change v (⟨x, hx⟩ + ⟨y, hy⟩) = u (⟨x, hx⟩ + ⟨y, hy⟩)
    simp [ih, jh]
  | smul s x hx ih =>
    change v (s • ⟨x, hx⟩) = u (s • ⟨x, hx⟩)
    simp [ih]

lemma restrict_spanMap (h : IsBC σ f) (p : Submodule K M) :
    IsBC σ (f.restrict (p := p) (fun _ => mem_spanMap_of_mem f)) :=
  (h.restrict_iff_spanMap _).mpr rfl

lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff

lemma linearIndependent_comp_iff {f : M → N} (h : IsBC σ f)
    {ι : Type*} (v : ι → M) :
    LinearIndependent L (f ∘ v) ↔ LinearIndependent K v := by
  rw [linearIndependent_iff_notMem_span, linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr ?_
  rw [Set.image_comp, comp_apply, h.apply_mem_span_image_iff]

lemma map_injective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Injective a' ↔ Injective a := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← h.spanMap_injective.eq_iff,
    h.spanMap_ker h' hs, spanMap_bot]

lemma map_surjective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Surjective a' ↔ Surjective a := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, ← h'.spanMap_injective.eq_iff,
    h.spanMap_range hs, h'.spanMap_top]

end
end OAI.NumberTheory.Transcendence.IsBC
