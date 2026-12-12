module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

/-! # Optimal bases of local tests

Existence and properties of a greedy (maximum weight) basis, and
basic API for flags and linear maps respecting them (`Pulls`).
To compare costs via arbitrary linear combinations see also
`le_cost_of_mem_flag`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {B : Tests K L W} {C : Tests K L X}
  {E : IntermediateField K L}

/-! ## Flags and filtered morphisms -/

/-- Precomposition by f. -/
def pre (L : Type) [Field L] [Algebra K L] (f : V →ₗ[K] W) :
    (W →ₗ[K] L) →ₗ[L] (V →ₗ[K] L) where
  toFun ℓ := ℓ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


lemma pre_apply (f : V →ₗ[K] W) (g : W →ₗ[K] L) : pre L f g = g.comp f := rfl

lemma pre_injective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Surjective f) : Injective (pre L f) := by
  intro ℓ ℓ' h
  ext w
  obtain ⟨v, rfl⟩ := hf w
  exact DFunLike.congr_fun h v

lemma pre_surjective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Injective f) : Surjective (pre L f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro ℓ
  exact ⟨ℓ.comp g, by rw [pre_apply, LinearMap.comp_assoc, hg]; rfl⟩

lemma Spans.comp (h : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).Spans := by
  change Submodule.span L (Set.range (pre L f ∘ B.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (pre_surjective L hf)

lemma Spans.restrict (h : A.Spans) (U : Submodule K V) : (A.restrict U).Spans :=
  h.comp U.subtype_injective

lemma DefinedOver.comp (h : B.DefinedOver E) (f : V →ₗ[K] W) :
    (B.comp f).DefinedOver E := fun j x => h j (f x)

lemma DefinedOver.restrict (h : A.DefinedOver E) (U : Submodule K V) :
    (A.restrict U).DefinedOver E := h.comp U.subtype

lemma DefinedOver.sub (h : A.DefinedOver E) [Finite J] (r : J → A.ι) :
    (A.sub r).DefinedOver E := fun j => h (r j)

lemma row_mem_flag_of_le {i : A.ι} {s : ℝ} (h : s ≤ A.wt i) :
    A.row i ∈ A.flag s :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma row_mem_flag (A : Tests K L V) (i) : A.row i ∈ A.flag (A.wt i) :=
  row_mem_flag_of_le le_rfl

lemma flag_le_iff {s : ℝ} {p : Submodule L (V →ₗ[K] L)} :
    A.flag s ≤ p ↔ ∀ i, s ≤ A.wt i → A.row i ∈ p := by
  constructor
  · exact fun h _ hi => h (row_mem_flag_of_le hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

lemma flag_antitone (A : Tests K L V) : Antitone A.flag :=
  fun _ _ h => flag_le_iff.mpr fun _ hi => row_mem_flag_of_le (h.trans hi)

lemma Spans.flag_eq_top (h : A.Spans) {s : ℝ} (hw : ∀ i, s ≤ A.wt i) :
    A.flag s = ⊤ := by
  apply top_unique
  calc
    _ = _ := h.symm
    _ ≤ _ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (hw i)

lemma Pulls.mem {f : V →ₗ[K] W} (h : A.Pulls B f) {s} {ℓ} (hℓ : ℓ ∈ B.flag s) :
    ℓ.comp f ∈ A.flag s := by
  have : B.flag s ≤ (A.flag s).comap (pre L f) :=
    flag_le_iff.mpr fun i hi => A.flag_antitone hi (h i)
  exact this hℓ

lemma Pulls.trans {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls B f) (k : B.Pulls C g) :
    A.Pulls C (g.comp f) :=
  fun i => h.mem (k i)

lemma Pulls.refl (A : Tests K L V) : A.Pulls A LinearMap.id :=
  fun i => A.row_mem_flag i

lemma pulls_comp (B : Tests K L W) (f : V →ₗ[K] W) : (B.comp f).Pulls B f :=
  fun i => (B.comp f).row_mem_flag i

lemma pulls_restrict (A : Tests K L V) (U : Submodule K V) : (A.restrict U).Pulls A U.subtype :=
  A.pulls_comp _

lemma pulls_sub (A : Tests K L V) [Finite J] (r : J → A.ι) :
    A.Pulls (A.sub r) LinearMap.id :=
  fun j => A.row_mem_flag (r j)

lemma Pulls.of_comp {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls C (g.comp f)) :
    A.Pulls (C.comp g) f :=
  fun i => h i

/-! ## Bases -/

lemma IsBasis.spans_sub [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (A.sub r).Spans := h.1

lemma IsBasis.spans [Finite J] {r : J → A.ι} (h : A.IsBasis r) : A.Spans := by
  apply top_unique
  refine h.1.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩

lemma IsBasis.injective [Finite J] {r : J → A.ι} (h : A.IsBasis r) : Injective r :=
  fun _ _ h' => h.2.injective (congrArg A.row h')

def IsBasis.basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    Basis J L (V →ₗ[K] L) :=
  Basis.mk h.2 h.1.ge

lemma IsBasis.coe_basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (h.basis : J → _) = A.row ∘ r := by
  simp [basis]

lemma IsBasis.basis_apply [Finite J] {r : J → A.ι} (h : A.IsBasis r) (j) :
    h.basis j = A.row (r j) :=
  congrFun h.coe_basis _

/-- A greedy basis: one of maximum total weight. -/
structure Optimal (A : Tests K L V) [Fintype J] (r : J → A.ι) : Prop where
  isBasis : A.IsBasis r
  sum_eq : ∑ i, A.wt (r i) = A.cost

section
variable [FiniteDimensional K V]

lemma IsBasis.card [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    Fintype.card J = finrank K V := by
  rw [← finrank_linearMap_self K L, finrank_eq_card_basis h.basis]

lemma isBasis_of_li [Fintype J] {r : J → A.ι} (hc : Fintype.card J = finrank K V)
    (h : LinearIndependent L (A.row ∘ r)) : A.IsBasis r :=
  ⟨h.span_eq_top_of_card_eq_finrank' (by rw [hc, finrank_linearMap_self]), h⟩

lemma IsBasis.reindex [Fintype J] {r : J → A.ι} (h : A.IsBasis r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.IsBasis (r ∘ e) :=
  isBasis_of_li ((Fintype.card_congr e).trans h.card) (h.2.comp _ e.injective)

lemma Optimal.reindex [Fintype J] {r : J → A.ι} (h : A.Optimal r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.Optimal (r ∘ e) :=
  ⟨h.isBasis.reindex e, (e.sum_comp (A.wt ∘ r)).trans h.sum_eq⟩

lemma Spans.exists_isBasis (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r := by
  obtain ⟨I,r,hr,span,li⟩ := exists_linearIndependent' L A.row
  have : Finite I := .of_injective _ hr
  let := Fintype.ofFinite I
  have hr : A.IsBasis r := ⟨span.trans h,li⟩
  exact ⟨_, hr.reindex (Fintype.equivFinOfCardEq hr.card).symm⟩

omit [FiniteDimensional K V] in
private lemma candidates_finite (A : Tests K L V) :
    Set.Finite {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b} := by
  refine (Set.finite_range (fun r : Fin (finrank K V) → A.ι => ∑ i, A.wt (r i))).subset ?_
  rintro _ ⟨r, _, rfl⟩
  exact ⟨r,rfl⟩

lemma Spans.exists_optimal (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.Optimal r := by
  obtain ⟨u,hu⟩ := h.exists_isBasis
  obtain ⟨r,hr,he⟩ := Set.Nonempty.csSup_mem (by exact ⟨_,u,hu,rfl⟩) A.candidates_finite
  exact ⟨r,hr,he⟩

lemma Spans.exists_optimal' (h : A.Spans) [Fintype J] (hc : Fintype.card J = finrank K V) :
    ∃ r : J → A.ι, A.Optimal r := by
  obtain ⟨_,hr⟩ := h.exists_optimal
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hc)⟩

lemma IsBasis.le_cost [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    ∑ i, A.wt (r i) ≤ A.cost := by
  let e := (Fintype.equivFinOfCardEq h.card).symm
  exact le_csSup A.candidates_finite.bddAbove ⟨_, h.reindex e, e.sum_comp (A.wt ∘ r)⟩

lemma Spans.cost_eq_sum [Fintype A.ι] (h : A.Spans)
    (hc : Fintype.card A.ι = finrank K V) : A.cost = ∑ i, A.wt i := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  rw [← hr.sum_eq]
  exact (Equiv.ofBijective r
    ⟨hr.isBasis.injective, Finite.injective_iff_surjective.mp hr.isBasis.injective⟩).sum_comp A.wt

lemma Spans.wt_dim_le (h : A.Spans) {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * finrank K V ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm (r i))

lemma Spans.le_wt_dim (h : A.Spans) {m : ℝ} (hm : ∀ i, A.wt i ≤ m) :
    A.cost ≤ m * finrank K V := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm (r i))

lemma Spans.cost_const (h : A.Spans) {m : ℝ} (hm : ∀ i, A.wt i = m) :
    A.cost = m * finrank K V :=
  le_antisymm (h.le_wt_dim fun i => (hm i).le) (h.wt_dim_le fun i => (hm i).ge)

lemma Spans.cost_dim_zero (h : A.Spans) (hc : finrank K V = 0) : A.cost = 0 := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  have : IsEmpty (Fin (finrank K V)) := by rw [hc]; infer_instance
  rw [← hr.sum_eq, Finset.univ_eq_empty, Finset.sum_empty]

/-! ## Exchange -/

omit [FiniteDimensional K V] in
lemma update_li [DecidableEq J] (b : Basis J K V) {x : V} {i : J}
    (hx : b.repr x i ≠ 0) : LinearIndependent K (update (b : J → V) i x) := by
  refine b.linearIndependent.update _ _ ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hx, ?_⟩
  rw [one_smul, b.linearCombination_repr]

variable [Fintype J]

lemma sum_apply_update {α : Type} [DecidableEq J] (f : α → ℝ) (g : J → α) (i : J) (x : α) :
    ∑ j, f (update g i x j) = f x - f (g i) + ∑ j, f (g j) := by
  change (∑ j, (f ∘ update g i x) j) = _
  rw [comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f (g j)) (Finset.mem_univ i),
    ← Finset.erase_eq]
  rw [← add_assoc, sub_add_cancel]
  rfl

namespace Optimal

variable {r : J → A.ι}

/-- In the expansion of any row in a greedy basis, only terms of
at least that weight occur. -/
lemma wt_le (h : A.Optimal r) {i : J} {j : A.ι}
    (hc : h.isBasis.basis.repr (A.row j) i ≠ 0) : A.wt j ≤ A.wt (r i) := by
  classical
  have : A.IsBasis (update r i j) := by
    apply isBasis_of_li h.isBasis.card
    rw [comp_update, ← h.isBasis.coe_basis]
    exact update_li _ hc
  have hb := this.le_cost
  rw [sum_apply_update, h.sum_eq, add_le_iff_nonpos_left] at hb
  exact sub_nonpos.mp hb

lemma repr_eq_zero (h : A.Optimal r) {s : ℝ} {ℓ} (hℓ : ℓ ∈ A.flag s)
    {i : J} (hi : A.wt (r i) < s) : h.isBasis.basis.repr ℓ i = 0 := by
  have : A.flag s ≤ LinearMap.ker (h.isBasis.basis.coord i) := by
    refine flag_le_iff.mpr fun j hj => ?_
    change h.isBasis.basis.repr (A.row j) i = 0
    by_contra hc
    exact hi.not_ge (hj.trans (h.wt_le hc))
  exact this hℓ

/-- A greedy basis is filtered-equivalent to the entire family. -/
lemma pulls (h : A.Optimal r) : (A.sub r).Pulls A LinearMap.id := by
  intro j
  change A.row j ∈ _
  rw [← h.isBasis.basis.sum_repr (A.row j)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : h.isBasis.basis.repr (A.row j) i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    rw [h.isBasis.basis_apply]
    exact row_mem_flag_of_le (A := A.sub r) (i := i) (h.wt_le hi)

end Optimal

lemma exists_perm_repr (b : Basis J K V) {x : J → V} (hli : LinearIndependent K x) :
    ∃ σ : Equiv.Perm J, ∀ i, b.repr (x i) (σ i) ≠ 0 := by
  classical
  have := (b.is_basis_iff_det.mp ⟨hli,
    hli.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩).ne_zero
  rw [Basis.det_apply, Matrix.det_apply'] at this
  obtain ⟨σ,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)⟩

lemma le_cost_of_mem_flag (h : A.Spans) {x : J → V →ₗ[K] L} {w : J → ℝ}
    (hc : Fintype.card J = finrank K V) (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  obtain ⟨σ,hσ⟩ := exists_perm_repr hr.isBasis.basis hli
  calc
    _ ≤ ∑ i, A.wt (r (σ i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_not_gt fun hi => hσ i (hr.repr_eq_zero (hw i) hi)
    _ = A.cost := (Equiv.sum_comp σ (A.wt ∘ r)).trans hr.sum_eq

/-! ## Restriction and quotient inequalities -/

omit [FiniteDimensional K V] in
private lemma li_sum {I : Type} [Fintype I] {f : V →ₗ[K] W}
    {x : I → V} {y : J → V} (hx : LinearIndependent K (f ∘ x)) (hy : LinearIndependent K y)
    (h0 : ∀ j, f (y j) = 0) :
    LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  have h1 := congrArg f h
  simp only [map_add, map_sum, map_smul, Sum.elim_inr, h0, smul_zero, Finset.sum_const_zero, add_zero,
    map_zero] at h1
  have hi : ∀ i, g (.inl i) = 0 := hx _ h1
  simp only [hi, zero_smul, Finset.sum_const_zero, zero_add] at h
  rintro (i|j)
  · exact hi i
  · exact hy _ h j

variable [FiniteDimensional K W]

/-- Along a short exact sequence, if the quotient map respects
filtrations, restricted cost on kernel plus cost on quotient is at
most cost on total space. -/
lemma Pulls.cost_add_cost_le [FiniteDimensional K X]
    {f : V →ₗ[K] W} (h : A.Pulls B f) (hA : A.Spans) (hB : B.Spans)
    (hf : Surjective f)
    {g : X →ₗ[K] V} (hg : Injective g) (hgf : LinearMap.range g = LinearMap.ker f) :
    (A.comp g).cost + B.cost ≤ A.cost := by
  obtain ⟨r, hr⟩ := (hA.comp hg).exists_optimal
  obtain ⟨s, hs⟩ := hB.exists_optimal
  have he : _ = _ := Fintype.sum_sum_type
    (Sum.elim ((A.comp g).wt ∘ r) (B.wt ∘ s))
  simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, hr.sum_eq, hs.sum_eq] at he
  rw [← he]
  refine le_cost_of_mem_flag
    (x := Sum.elim (A.row ∘ r) (pre L f ∘ B.row ∘ s)) hA ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top,
      ← hgf, LinearMap.finrank_range_of_inj hg, add_comm]
  · apply li_sum (f := pre L g)
    · exact hr.isBasis.2
    · exact hs.isBasis.2.map' _ (LinearMap.ker_eq_bot.mpr (pre_injective L hf))
    · intro j
      ext x
      have : f (g x) = 0 :=
        LinearMap.mem_ker.mp (hgf.le ⟨x,rfl⟩)
      change B.row (s j) (f (g x)) = 0
      rw [this,map_zero]
  · rintro (i|j)
    · exact A.row_mem_flag (r i)
    · exact h (s j)

lemma Pulls.cost_surjective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Surjective f) :
    (A.restrict (LinearMap.ker f)).cost + B.cost ≤ A.cost :=
  h.cost_add_cost_le hA hB hf (Submodule.subtype_injective _) (Submodule.range_subtype _)

omit [FiniteDimensional K W] in
lemma Pulls.cost_ker_range {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) :
    (A.restrict (LinearMap.ker f)).cost + (B.restrict (LinearMap.range f)).cost ≤ A.cost := by
  have h' : A.Pulls (B.restrict _) f.rangeRestrict := fun j => h j
  rw [← f.ker_rangeRestrict]
  exact h'.cost_surjective hA (hB.restrict _) (LinearMap.range_eq_top.mp f.range_rangeRestrict)

omit [FiniteDimensional K V] in
lemma Spans.cost_bot (hA : A.Spans) : (A.restrict ⊥).cost = 0 :=
  (hA.restrict _).cost_dim_zero (by simp)

lemma Pulls.cost_bijective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Bijective f) : B.cost ≤ A.cost := by
  have h' := h.cost_surjective hA hB hf.2
  rwa [LinearMap.ker_eq_bot.mpr hf.1, hA.cost_bot, zero_add] at h'

lemma Pulls.cost_id {A' : Tests K L V} (h : A.Pulls A' LinearMap.id)
    (hA : A.Spans) (hB : A'.Spans) : A'.cost ≤ A.cost :=
  h.cost_bijective hA hB bijective_id

lemma Spans.cost_equiv (hB : B.Spans) (e : V ≃ₗ[K] W) :
    (B.comp e.toLinearMap).cost = B.cost := by
  have hA := hB.comp (f := e.toLinearMap) e.injective
  have h : B.Pulls (B.comp e.toLinearMap) e.symm.toLinearMap := by
    apply Pulls.of_comp
    simpa using Pulls.refl B
  exact le_antisymm (h.cost_bijective hB hA e.symm.bijective)
    ((B.pulls_comp _).cost_bijective hA hB e.bijective)

omit [FiniteDimensional K W] in
lemma Spans.cost_comp (hB : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).cost = (B.restrict (LinearMap.range f)).cost :=
  (hB.restrict _).cost_equiv (LinearEquiv.ofInjective f hf)

lemma Spans.cost_top (hA : A.Spans) : (A.restrict ⊤).cost = A.cost :=
  hA.cost_equiv (Submodule.topEquiv)

lemma Spans.cost_le_sub (hA : A.Spans) (U : Submodule K V)
    {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * (finrank K V - (finrank K U : ℝ)) ≤ A.cost - (A.restrict U).cost := by
  let T : Tests K L (V ⧸ U) :=
    { ι := _
      row := finBasis L ((V ⧸ U) →ₗ[K] L)
      wt := fun _ => m }
  have hT : T.Spans := (finBasis L ((V ⧸ U) →ₗ[K] L)).span_eq
  have h : A.Pulls T U.mkQ := by
    intro i
    rw [hA.flag_eq_top hm]
    trivial
  have h' := h.cost_surjective hA hT U.mkQ_surjective
  rw [U.ker_mkQ, hT.cost_const (m := m) (fun _ => rfl)] at h'
  rw [← U.finrank_quotient_add_finrank, Nat.cast_add, add_sub_cancel_right]
  exact le_sub_iff_add_le'.mpr h'

lemma Spans.cost_le_diff (hA : A.Spans) {U T : Submodule K V} (h : T ≤ U)
    {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * (finrank K U - (finrank K T : ℝ)) ≤ (A.restrict U).cost - (A.restrict T).cost := by
  have hi := Submodule.inclusion_injective h
  have hh := (hA.restrict U).cost_le_sub (LinearMap.range (Submodule.inclusion h)) hm
  rw [LinearMap.finrank_range_of_inj hi, ← (hA.restrict U).cost_comp hi] at hh
  exact hh

/-- There are only finitely many possible restriction costs. -/
lemma Spans.finite_cost (hA : A.Spans) :
    Set.Finite (Set.range fun U => (A.restrict U).cost) := by
  classical
  let := Fintype.ofFinite A.ι
  refine (Set.finite_range (fun s : Finset A.ι => ∑ i ∈ s, A.wt i)).subset ?_
  rintro _ ⟨U,rfl⟩
  obtain ⟨r, hr⟩ := (hA.restrict U).exists_optimal
  change (A.restrict U).cost ∈ _
  rw [← hr.sum_eq]
  exact ⟨Finset.univ.image r, Finset.sum_image hr.isBasis.injective.injOn⟩
end

/-! ## Coordinate API -/

lemma definedOver_basis [Fintype J] (b : Basis J K V) :
    A.DefinedOver E ↔ ∀ i j, A.row i (b j) ∈ E := by
  refine ⟨fun h i j => h i (b j), fun h i x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  exact E.sum_mem fun j _ => by
    rw [map_smul, Algebra.smul_def]
    exact E.mul_mem (E.algebraMap_mem _) (h _ _)

variable [Finite d] [Finite J]

lemma matrix_apply (T : Tests K L (d → K)) (i : T.ι) (j : d) :
    T.matrix i j = T.row i (Pi.basisFun K d j) :=
  Basis.constr_symm_apply _ _ _ _

lemma matrix_ofMatrix (K : Type) [Field K] [Algebra K L] (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).matrix = M := by
  ext i j
  exact congrFun (((Pi.basisFun K d).constr L).symm_apply_apply (M i)) j

lemma ofMatrix_matrix (T : Tests K L (d → K)) :
    ofMatrix K T.matrix T.wt = T := by
  cases T with
  | mk I R w =>
    change mk I (fun j => ((Pi.basisFun K d).constr L)
      (((Pi.basisFun K d).constr L).symm (R j))) w = _
    simp only [LinearEquiv.apply_symm_apply]

lemma definedOver_matrix (T : Tests K L (d → K)) :
    T.DefinedOver E ↔ ∀ i j, T.matrix i j ∈ E := by
  let := Fintype.ofFinite d
  simp only [matrix_apply]
  exact definedOver_basis _

lemma ofMatrix_definedOver (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).DefinedOver E ↔ ∀ i j, M i j ∈ E := by
  rw [definedOver_matrix, matrix_ofMatrix]
  rfl

lemma matrix_li_iff (T : Tests K L (d → K)) :
    LinearIndependent L T.matrix.row ↔ LinearIndependent L T.row := by
  -- row coordinates are via a linear equivalence
  let e := ((Pi.basisFun K d).constr (M' := L) L).symm
  exact ⟨LinearIndependent.of_comp e.toLinearMap, fun h => h.map' e.toLinearMap e.ker⟩

lemma ofMatrix_cost {d : Type} [Fintype d] (K : Type) [Field K] [Algebra K L] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (w : d → ℝ) :
    (ofMatrix K M w).cost = ∑ i, w i := by
  let : Fintype (ofMatrix K M w).ι := inferInstanceAs (Fintype d)
  exact (ofMatrix_spans K h w).cost_eq_sum (finrank_fintype_fun_eq_card K).symm

variable (K L d)

lemma coords_apply (i : d) (x : d → K) :
    (coords K L d).row i x = algebraMap K L (x i) := rfl

lemma matrix_coords [DecidableEq d] :
    (coords K L d).matrix = (1 : Matrix d d L) := by
  ext i j
  rw [matrix_apply, coords_apply, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  split <;> simp

lemma coords_li : LinearIndependent L (coords K L d).row := by
  classical
  let := Fintype.ofFinite d
  rw [← matrix_li_iff, matrix_coords]
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := (1 : Matrix d d L))).mpr isUnit_one

lemma coords_spans : (coords K L d).Spans := by
  let h : Fintype d := Fintype.ofFinite d
  let : Fintype (coords K L d).ι := h
  apply (coords_li K L d).span_eq_top_of_card_eq_finrank'
  rw [finrank_linearMap_self, finrank_fintype_fun_eq_card]
  rfl

lemma coords_definedOver (E : IntermediateField K L) : (coords K L d).DefinedOver E :=
  fun _ _ => E.algebraMap_mem _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
