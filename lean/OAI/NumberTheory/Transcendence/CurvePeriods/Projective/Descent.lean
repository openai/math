module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.FieldTheory.Galois.GaloisClosure
import OAI.NumberTheory.Transcendence.CurvePeriods.RootI

/-!
# Descent for the subspace theorem

* Transport projective product results along field extensions.
* It suffices to work with the joint subspace property over arbitrarily
  large Galois number fields containing i, provided we can capture any given
  archimedean coefficient over large enough choices of field. We formulate
  this capture hypothesis as eventual membership in prescribed coefficient
  fields. See `descent`. Compare cor:extension of paper 6.
* Also record some details on models of algebraic closures of completions
  and compatibility with coefficients lying in the completion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Descent

open Arith NumberField Filter
open scoped Classical

attribute [local instance] primes_fact

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} [Fintype d]

/-! ## Clarifications on the product statements -/

/-- In particular, when considering matrices with entries in a coefficient
subfield, it makes no difference to test linear independence over that
subfield or over the ambient field. -/
lemma map_li_iff {k l : Type*} [Field k] [Field l] (M : Matrix d d k) (f : k →+* l) :
    LinearIndependent l (M.map f).row ↔ LinearIndependent k M.row := by
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0 ↔ _
  rw [← f.map_det, map_ne_zero_iff f f.injective]

omit [Fintype d] in
/-- Agreement with the base-two normalization in the manuscript. -/
lemma exp_mul_height (a : ℝ) (x : d → K) :
    Real.exp (a * projHt x) =
      (2 : ℝ) ^ (a * ∑ᶠ v : Place K, v.weight * (Real.log (supNormAt v x) / Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_finsum]
  unfold projHt
  have h := (Real.log_pos (x := 2) (by norm_num)).ne'
  simp only [mul_left_comm (Real.log 2), mul_div_cancel₀ _ h]

/-- At a finite place we really do model `overline{K_v}` with its norm.
Take `p = v.resPrime` in this lemma. It applies to any embedding
representing the place, as used in `ProjectiveAt`. -/
lemma finite_closure_model {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (σ : K →+* PadicAlgCl p) (h : ∀ x, ‖σ x‖ = v.place.abv x) :
    ∃ τ : v.place.Completion →+* PadicAlgCl p, (∀ x, ‖τ x‖ = ‖x‖) ∧
      (∀ x, τ (algebraMap K _ x) = σ x) ∧
      (letI := τ.toAlgebra; IsAlgClosure v.place.Completion (PadicAlgCl p)) := by
  let f := v.extension σ ((PPlace.ofHom_eq_iff _ _).mpr h)
  refine ⟨f.toRingHom, v.norm_algHom f, v.extension_apply σ _, ?_⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] v.place.Completion (PadicAlgCl p) :=
    .of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨inferInstance, .tower_top (K := ℚ_[p]) _⟩

lemma exists_realization (v : Place K) :
    ∃ τ : v.Completion →+* closureAt v.base, ∀ x, ‖τ x‖ = ‖x‖ := by
  cases v with
  | inf w => exact ⟨_, Place.Infinity.norm_embedding w⟩
  | fin w =>
    let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
    obtain ⟨τ,hτ,_⟩ := finite_closure_model v _ v.norm_embedding
    exact ⟨τ,hτ⟩

variable {P : IntermediateField ℚ ℂ} (hP : qbar ≤ P)

include hP in
lemma coeffFieldAt_algebraicClosure (b) :
    algebraicClosure ℚ _ ≤ coeffFieldAt P b := by
  cases b
  · exact hP
  · exact le_rfl

/-- Pull back an intermediate field across an embedding; making it an
intermediate field over K by the compatibility assumption. -/
def pull {L D : Type} [Field L] [CharZero L] [Algebra K L] [Field D] [CharZero D]
    (E : IntermediateField ℚ D) (σ : L →+* D) (h : ∀ x : K, σ (algebraMap K L x) ∈ E) :
    IntermediateField K L :=
  { E.comap σ.toRatAlgHom with algebraMap_mem' := h }

/-- Intersection of the coefficient field with the completion. -/
def cut {v : Place K} (τ : v.Completion →+* closureAt v.base) :
    IntermediateField K v.Completion :=
  pull (coeffFieldAt P v.base) τ fun x => coeffFieldAt_algebraicClosure hP v.base
    (mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map
      (τ.comp (algebraMap K _)).toRatAlgHom).isAlgebraic))

lemma cut_mem {v : Place K} (τ : v.Completion →+* closureAt v.base) (x) :
    x ∈ cut hP τ ↔ τ x ∈ coeffFieldAt P v.base := Iff.rfl

/-- Comment following def:joint. -/
theorem joint_cut (h : GeneralProjective P) (S : Marks K)
    (τ : ∀ v : S, v.val.Completion →+* closureAt v.val.base)
    (hτ : ∀ v x, ‖τ v x‖ = ‖x‖) :
    JointSubspace S (fun v => cut hP (τ v)) := by
  intro d _ hd M hM hE
  change ProductConclusion S (fun v x i => ‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖)
  let σ v := (τ v).comp (algebraMap K _)
  have hp := h K S d hd σ (fun v _ => by simp [σ, hτ]) (fun v => (M v).map (τ v))
    (fun v => (map_li_iff ..).mpr (hM v)) (fun v i j => (cut_mem ..).mp (hE v i j))
  convert hp using 1
  funext v x i
  rw [← hτ v, (τ v).map_mulVec]
  rfl

/-! ## Local lifts -/

omit [NumberField K] in
lemma eq_or_conj (σ τ : K →+* ℂ) (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    σ = τ ∨ ComplexEmbedding.conjugate σ = τ :=
  InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ h)

/-- Extend the embedding representing the restriction of w, to a norm-preserving
embedding of w's completion. -/
lemma lift (j : F →+* K) (w : Place K) {b : Option Nat.Primes} (hb : w.base = b)
    (σ : F →+* closureAt b) (hσ : ∀ x, ‖σ x‖ = w.abv (j x)) :
    ∃ τ : w.Completion →+* closureAt b, (∀ x, ‖τ x‖ = ‖x‖) ∧
      (∀ x, τ (algebraMap K _ (j x)) = σ x) := by
  subst b
  cases w with
  | inf v =>
    let τ := Place.Infinity.embedding v
    let σ₀ := τ.comp ((algebraMap K _).comp j)
    have hτ : ∀ x, ‖τ x‖ = ‖x‖ := Place.Infinity.norm_embedding v
    change F →+* ℂ at σ
    change ∀ x, ‖σ x‖ = _ at hσ
    rcases eq_or_conj σ₀ σ (by simp [hσ, σ₀, hτ]) with h|h
    · exact ⟨τ, hτ, RingHom.congr_fun h⟩
    · refine ⟨ComplexEmbedding.conjugate τ, ?_, RingHom.congr_fun h⟩
      intro x
      change ‖ComplexEmbedding.conjugate τ x‖ = _
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, hτ]
  | fin v =>
    let p := v.resPrime.val
    let w : PPlace K p := ⟨v,rfl⟩
    change F →+* PadicAlgCl p at σ
    have h₀ : PPlace.ofHom p (w.embedding.comp j) = PPlace.ofHom p σ :=
      (PPlace.ofHom_eq_iff ..).mpr fun x => by
        rw [RingHom.comp_apply, w.norm_embedding, PPlace.abv_ofHom]
        exact (hσ x).symm
    obtain ⟨g,hg⟩ := (PPlace.ofHom_eq_iff_exists_aut ..).mp h₀
    let τ := g.toAlgHom.comp (w.extension w.embedding w.ofHom_embedding)
    refine ⟨τ.toRingHom, w.norm_algHom τ, fun x => ?_⟩
    change g (w.extension _ _ (algebraMap K w.place.Completion (j x))) = _
    rw [PPlace.extension_apply]
    exact hg x

/-! ## Global descent along a field extension -/

variable (j : F →+* K) (S : Marks F)

lemma finite_above :
    (Place.comap j ⁻¹' {v | v ∈ S}).Finite :=
  S.finite_set.preimage' fun v _ => Place.finite_comap j v

/-- Mark all places above marked places. -/
def above : Marks K :=
  ⟨((finite_above j S).preimage Place.fin_injective.injOn).toFinset⟩

lemma mem_above {w : Place K} : w ∈ above j S ↔ w.comap j ∈ S := by
  cases w with
  | inf _ => exact Iff.rfl
  | fin _ =>
    rw [Marks.mem_fin]
    exact Set.Finite.mem_toFinset _

def below (w : above j S) : S :=
  ⟨w.val.comap j, (mem_above ..).mp w.property⟩

lemma above_empty (h : S.finite = ∅) : (above j S).finite = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w
  rw [← Marks.mem_fin, mem_above, Place.comap_fin, Marks.mem_fin, h]
  simp

lemma sum_weight_above (v : S) :
    (∑ w : above j S with below j S w = v, w.val.weight) = v.val.weight := by
  rw [Finset.sum_filter, ← Place.sum_weight_comap j v.val]
  rw [← finsum_eq_sum_of_fintype]
  let f (w : Place K) := if Place.comap j w = v.val then w.weight else 0
  have h := finsum_subtype_eq_finsum_cond (f := f) (· ∈ above j S)
  convert h using 1
  · apply finsum_congr
    intro w
    simp only [f, Subtype.ext_iff, below]
  · apply finsum_congr
    intro w
    by_cases hw : w ∈ above j S
    · simp [hw, f]
    · have : Place.comap j w ≠ v.val :=
        fun he => hw ((mem_above ..).mpr (he.symm ▸ v.property))
      simp [hw, this]

lemma normalizedProduct_above
    {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (x : d → F) :
    normalizedProduct n (fun k => j (x k)) = normalizedProduct m x := by
  unfold normalizedProduct
  rw [← Finset.prod_fiberwise _ (below j S)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_weight_above j S v, Real.rpow_sum_of_nonneg
    (div_nonneg (hm ..) (supNormAt_nonneg ..)) (fun w _ => w.val.weight_pos.le)]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hw
  rw [h, supNormAt_map]
  rfl

lemma of_above {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (hn : ProductConclusion (above j S) n) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,hsol⟩ := hn ε hε
  let J : (d → F) →ₛₗ[j] (d → K) :=
    { toFun := fun x i => j (x i)
      map_add' := fun _ _ => funext fun _ => map_add j _ _
      map_smul' := fun _ _ => funext fun _ => map_mul j _ _ }
  refine ⟨U.image (Submodule.comap J), ?_, ?_⟩
  · intro W hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hW
    intro e
    apply hU V hV
    apply top_unique
    rw [← (Pi.basisFun K d).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have : Pi.basisFun F d i ∈ V.comap J := e.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at this
    have hJ : J (Pi.basisFun F d i) = Pi.basisFun K d i := by
      ext k
      change j _ = _
      by_cases hki : k = i <;> simp [hki]
    rwa [hJ] at this
  intro x hx hi
  have hx' : (fun k => j (x k)) ≠ 0 :=
    fun r => hx (funext fun k => (map_eq_zero j).mp (congrFun r k))
  rw [← normalizedProduct_above j S hm h, ← projHt_map j] at hi
  obtain ⟨V,hV,hxV⟩ := hsol _ hx' hi
  exact ⟨_, Finset.mem_image_of_mem _ hV, hxV⟩

/-- Coefficients at all places simultaneously. -/
abbrev Coeff (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, IntermediateField K w.Completion

def marks (E : Coeff K) (T : Marks K) : LocalCoeff T :=
  fun w => E w.val

/-- Any compatible embedding can realize x in the coefficient field. -/
def Captures (E : Coeff K) (b : Option Nat.Primes) (x : closureAt b) : Prop :=
  ∀ (w : Place K), w.base = b →
    ∀ (τ : w.Completion →+* closureAt b), (∀ y, ‖τ y‖ = ‖y‖) →
      x ∈ τ '' (E w : Set w.Completion)

lemma of_capture (hd : 2 ≤ Fintype.card d) (E : Coeff K)
    (h : JointSubspace (above j S) (marks E _))
    (σ : ∀ v : S, F →+* closureAt v.val.base) (hσ : ∀ v x, ‖σ v x‖ = v.val.abv x)
    (L : ∀ v : S, Matrix d d (closureAt v.val.base))
    (hL : ∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row)
    (hc : ∀ v i k, Captures E _ (L v i k)) :
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun k => σ v (x k)) i‖) := by
  have lift_row (w : above j S) : let v := below j S w
      ∃ M : Matrix d d w.val.Completion,
      LinearIndependent w.val.Completion M.row ∧ (∀ i k, M i k ∈ E w.val) ∧
      ∀ (x : d → F) i, ‖M.mulVec (fun k => algebraMap K _ (j (x k))) i‖ =
        ‖(L v).mulVec (fun k => σ v (x k)) i‖ := by
    intro v
    have hb : w.val.base = v.val.base := (w.val.base_comap j).symm
    obtain ⟨τ,hτ,r⟩ := lift j _ hb (σ v) (fun x => (hσ v x).trans (w.val.abv_comap j x))
    choose m hm he using fun i k => hc v i k _ hb τ hτ
    have e : (Matrix.of m).map τ = L v := Matrix.ext he
    refine ⟨Matrix.of m, (map_li_iff _ τ).mp (e.symm ▸ hL v), hm, ?_⟩
    intro x i
    rw [← hτ, τ.map_mulVec, ← e]
    simp only [Function.comp_def, r]
  choose M hli hM happ using lift_row
  exact of_above j S (fun _ _ _ => norm_nonneg _)
    (n := fun w y i => ‖(M w).mulVec (fun k => algebraMap K _ (y k)) i‖) happ
    (h d hd M hli hM)

/-! ## Large Galois stages -/

abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

scoped instance stage_NumberField (L : Stage) : NumberField L :=
  @NumberField.mk _ _ _ L.finiteDimensional

scoped instance stage_IsGalois (L : Stage) : IsGalois ℚ L := L.isGalois

lemma eventually_mem (x : qbar) :
    ∀ᶠ L : Stage in atTop, x ∈ L.toIntermediateField :=
  (eventually_ge_atTop (.adjoin ℚ {x} : Stage)).mono fun _ =>
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp

variable (F) in
lemma eventually_embeds :
    ∀ᶠ L : Stage in atTop, Nonempty (F →+* L) := by
  let f : F →ₐ[ℚ] qbar := IsAlgClosed.lift
  let b := Module.finBasis ℚ F
  filter_upwards [eventually_all.mpr fun i => eventually_mem (f (b i))] with L h
  refine ⟨f.toRingHom.codRestrict L.toIntermediateField fun x => ?_⟩
  rw [← b.sum_repr x]
  change f _ ∈ _
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, f.commutes, ← Algebra.smul_def]
  exact L.toIntermediateField.smul_mem (h i)

variable {D : Type} [Field D] [CharZero D] [IsAlgClosed D]

lemma eventually_factors (f : F →+* D) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ j : F →+* L, ∀ x, τ (j x) = f x := by
  filter_upwards [eventually_embeds F] with L h τ
  let j : F →+* L := h.some
  obtain ⟨σ,hσ⟩ := Emb.exists_comp_eq j f
  let := τ.toAlgebra
  let a := σ.toRatAlgHom
  refine ⟨(a.restrictNormal L).toRingHom.comp j, fun x =>
    (a.restrictNormal_commutes L (j x)).trans (RingHom.congr_fun hσ x)⟩

lemma eventually_in_image {y : D} (hy : IsAlgebraic ℚ y) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ x, τ x = y := by
  let k := IntermediateField.adjoin ℚ {y}
  let : NumberField k :=
    @NumberField.mk _ _ _ (IntermediateField.adjoin.finiteDimensional hy.isIntegral)
  filter_upwards [eventually_factors (algebraMap k D)] with L h τ
  obtain ⟨j,hj⟩ := h τ
  exact ⟨_, hj ⟨y, IntermediateField.subset_adjoin ℚ _ rfl⟩⟩

lemma eventually_rootI :
    ∀ᶠ L : Stage in atTop, Nonempty (RootI L) :=
  (eventually_mem RootI.QI).mono fun _ h => ⟨⟨⟨_,h⟩,Subtype.ext RootI.QI_sq⟩⟩

/-! ## Descent -/

/-- At large stages with a chosen i, prescribe local coefficient fields. -/
abbrev Staged := ∀ (L : Stage), RootI L → Coeff L

variable (E : Staged)

lemma eventually_algebraic (b : Option Nat.Primes) {x : closureAt b} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  filter_upwards [eventually_in_image hx] with L h i w hw τ _
  obtain ⟨y,hy⟩ := h (τ.comp (algebraMap L _))
  exact ⟨_, (E L i w).algebraMap_mem y, hy⟩

/-- Eventual membership in the archimedean fields, at all places via
their chosen orientations. -/
def eventualField : IntermediateField ℚ ℂ where
  carrier := {x | ∀ᶠ L : Stage in atTop, ∀ (i : RootI L) (v : InfinitePlace L),
    (i.equiv v).symm x ∈ E L i (.inf v)}
  algebraMap_mem' x := .of_forall fun L i v => by
    rw [eq_ratCast, map_ratCast]
    rw [← map_ratCast (algebraMap L _)]
    exact IntermediateField.algebraMap_mem ..
  mul_mem' hx hy := (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_mul]; exact mul_mem (h i v) (k i v)
  add_mem' hx hy := (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_add]; exact add_mem (h i v) (k i v)
  inv_mem' x hx := Eventually.mono hx fun L h i v => by
    rw [map_inv₀]; exact inv_mem (h i v)

lemma mem_eventualField (x : ℂ) :
    x ∈ eventualField E ↔ ∀ᶠ L : Stage in atTop, ∀ (i : RootI L) (v : InfinitePlace L),
      (i.equiv v).symm x ∈ E L i (.inf v) := Iff.rfl

lemma qbar_le_eventualField : qbar ≤ eventualField E := by
  intro x hx
  rw [mem_eventualField]
  filter_upwards [eventually_in_image (mem_algebraicClosure_iff.mp hx)] with L h i v
  obtain ⟨y,hy⟩ := h (i.embedding v)
  rw [← hy, ← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
  exact IntermediateField.algebraMap_mem ..

lemma eventually_infinity {x : ℂ} (hx : x ∈ eventualField E)
    (hy : starRingEnd ℂ x ∈ eventualField E) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) none x := by
  rw [mem_eventualField] at hx hy
  filter_upwards [hx,hy] with L h k i w hw τ hτ
  cases w with
  | fin v => cases hw
  | inf v =>
    change _ →+* ℂ at τ
    change ∀ y, ‖τ y‖ = ‖y‖ at hτ
    rcases eq_or_conj (i.equiv v).toRingHom τ
        (fun y => (i.norm_equiv v y).trans (hτ y).symm) with rfl|rfl
    · exact ⟨_, h i v, RingEquiv.apply_symm_apply ..⟩
    refine ⟨_, k i v, ?_⟩
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact (congrArg (starRingEnd ℂ) ((i.equiv v).apply_symm_apply _)).trans
      (Complex.conj_conj x)

variable (hE : P ≤ eventualField E) (hc : ∀ x ∈ P, starRingEnd ℂ x ∈ P)
include hE hc

lemma eventually_captures (b) {x : closureAt b} (hx : x ∈ coeffFieldAt P b) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  cases b with
  | none => exact eventually_infinity E (hE hx) (hE (hc _ hx))
  | some _ => exact eventually_algebraic E _ (mem_algebraicClosure_iff.mp hx)

/-- To establish `ProjectiveAt`, it suffices to have archimedean
coefficient coverage and the joint property over the large fields, for the
marks above the original ones. In particular, if only archimedean places
are marked below then the same restriction suffices above (`above_empty`). -/
theorem descent
    (h : ∀ (L : Stage) (i : RootI L) (j : F →+* L),
      JointSubspace (above j S) (marks (E L i) _)) :
    ProjectiveAt S P := by
  intro d _ hd σ hσ M hM hm
  have he : ∀ᶠ L : Stage in atTop, ∀ v r s i, Captures (E L i) _ (M v r s) :=
    eventually_all.mpr fun v => eventually_all.mpr fun r => eventually_all.mpr fun s =>
      eventually_captures E hE hc _ (hm v r s)
  obtain ⟨L,hL,⟨j⟩,⟨i⟩⟩ := (he.and ((eventually_embeds F).and eventually_rootI)).exists
  exact of_capture j S hd (E L i) (h L i j) σ hσ M hM (fun _ _ _ => hL _ _ _ _)

omit hE hc

/-- The potentially smaller coefficient fields needed to run an extension
argument: only ground-field coefficients at finite places. -/
def narrow (i : RootI K) : Coeff K
  | .inf v => cut hP (i.equiv v).toRingHom
  | .fin _ => ⊥

lemma mem_narrow_inf (i : RootI K) (v : InfinitePlace K)
    (x : (Place.inf v).Completion) :
    x ∈ narrow hP i (.inf v) ↔ i.equiv v x ∈ P :=
  Iff.rfl

lemma le_eventualField_narrow :
    P ≤ eventualField (fun _ i => narrow hP i) := by
  intro x hx
  rw [mem_eventualField]
  exact .of_forall fun L i v => by
    rw [mem_narrow_inf, RingEquiv.apply_symm_apply]
    exact hx

include hc in
/-- Special case: combine with the polygon theorem's
`AllGeneric → JointSubspace` for cor:extension of paper 6. -/
theorem descent_narrow
    (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
          (i : RootI K) (T : Marks K),
        (S.finite = ∅ → T.finite = ∅) →
        JointSubspace T (marks (narrow hP i) T)) :
    ProjectiveAt S P :=
  descent S _ (le_eventualField_narrow hP) hc
    (fun L i j => h L i (above j S) (above_empty j S))

end Descent
end OAI.NumberTheory.Transcendence.CurvePeriods
