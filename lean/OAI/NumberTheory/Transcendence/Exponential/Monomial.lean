module

public import OAI.NumberTheory.Transcendence.Exponential.MClass
public import OAI.NumberTheory.Transcendence.Fields.Kaehler

import OAI.NumberTheory.Transcendence.Fields.Disjoint
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Free monomial subspaces

Given a rational vector space of multiplicative classes X, we record
a freeness property: linear independence of classes implies algebraic
independence. We prove recognition criteria (an independent basis,
linear independence of representatives) and consequences for
algebraic independence, transcendence degrees and supports of relations.

Over any coefficient field, Kähler dlog realizes the functionals on X
as weights of derivations on ℂ when freeness holds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open IntermediateField Fields Set

/-- Linear independence of classes in X implies algebraic independence. -/
def MonomialFree (K : Type*) [Field K] [Algebra K ℂ] (X : Submodule ℚ MClass) : Prop :=
  ∀ ⦃I : Type⦄ ⦃a : I → ℂ⦄, (∀ i, mclass (a i) ∈ X) →
    LinearIndependent ℚ (mclass ∘ a) → AlgebraicIndependent K a

open KaehlerDifferential

variable {K : Type*} [Field K] [Algebra K ℂ]
    {X Y : Submodule ℚ MClass} {ι : Type*} {a : ι → ℂ} {x y : ℂ}

/-! ## Logarithmic differentials -/

section

variable (K)

/-- Logarithmic differential on multiplicative classes. -/
def dlog : MClass →ₗ[ℚ] Ω[ℂ⁄K] :=
  MClass.lift (fun x => x⁻¹ • D K ℂ x) (by
    intro x y hx hy
    rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
    rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one, add_comm]) (by
    intro x hx _
    have : CharZero K := CharZero.of_module ℂ
    rw [D_eq_zero.mpr ((mem_algebraicClosure_iff.mp hx).tower_top K), smul_zero])

theorem dlog_mclass (x : ℂ) : dlog K (mclass x) = x⁻¹ • D K ℂ x := by
  by_cases hx : x = 0
  · simp [hx]
  exact MClass.lift_mclass _ _ _ hx

theorem smul_dlog_mclass (x : ℂ) : x • dlog K (mclass x) = D K ℂ x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [dlog_mclass, smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem dlog_mclass_mem (S : Submodule ℂ Ω[ℂ⁄K]) :
    dlog K (mclass x) ∈ S ↔ D K ℂ x ∈ S :=
  ⟨fun h => smul_dlog_mclass K x ▸ S.smul_mem _ h,
    fun h => (dlog_mclass K x).symm ▸ S.smul_mem _ h⟩

/-- Subspace of classes algebraic over K. -/
def mAlg : Submodule ℚ MClass := LinearMap.ker (dlog K)

end

theorem mclass_mem_alg : mclass x ∈ mAlg K ↔ IsAlgebraic K x := by
  rw [mAlg, LinearMap.mem_ker, ← D_eq_zero, ← Submodule.mem_bot ℂ, dlog_mclass_mem]
  rfl

theorem mAlg_mono {F L : IntermediateField K ℂ} (h : F ≤ L) : mAlg F ≤ mAlg L := by
  intro m
  obtain ⟨x, _, rfl⟩ := exists_mclass m
  rw [mclass_mem_alg, mclass_mem_alg]
  exact fun hx => hx.mono_base h

theorem mAlg_acl (F : IntermediateField K ℂ) : mAlg F.acl = mAlg F := by
  ext m
  obtain ⟨x, _, rfl⟩ := exists_mclass m
  rw [mclass_mem_alg, mclass_mem_alg, ← mem_acl, acl_acl, mem_acl]

theorem mAlg_qbar : mAlg qbar = ⊥ := by
  ext m
  obtain ⟨x, _, rfl⟩ := exists_mclass m
  rw [mclass_mem_alg, Submodule.mem_bot, mclass_eq_zero, isAlgebraic_iff_mem]

theorem alg_of_mclass_mem_span {s : Set ℂ} (h : mclass x ∈ Submodule.span ℚ (mclass '' s)) :
    x ∈ (adjoin K s).acl := by
  rw [mem_acl, ← mclass_mem_alg]
  refine SetLike.le_def.mp (Submodule.span_le.mpr ?_) h
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, mclass_mem_alg, ← mem_acl]
  exact le_acl _ (subset_adjoin K s hy)

theorem dSpan_eq (K : Type*) [Field K] [Algebra K ℂ] (s : Set ℂ) :
    dSpan K s = Submodule.span ℂ ((dlog K ∘ mclass) '' s) := by
  apply eq_of_forall_ge_iff
  intro S
  rw [dSpan_le, Submodule.span_le, image_subset_iff]
  simp only [subset_def, mem_preimage, Function.comp_apply, SetLike.mem_coe, dlog_mclass_mem]

theorem ai_iff_li_dlog :
    AlgebraicIndependent K a ↔ LinearIndependent ℂ (dlog K ∘ (mclass ∘ a)) := by
  rw [ai_iff_li_differential, linearIndependent_iff_notMem_span,
    linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr ?_
  rw [← Function.comp_assoc, image_comp, image_comp, ← dSpan, ← dSpan_eq]
  exact (dlog_mclass_mem K _).symm

theorem li_mclass_of_ai (ha : AlgebraicIndependent K a) :
    LinearIndependent ℚ (mclass ∘ a) :=
  ((ai_iff_li_dlog.mp ha).restrict_scalars (smul_left_injective ℚ one_ne_zero)).of_comp (dlog K)

/-- Chosen nonzero representative. -/
def mrep (m : MClass) : ℂ := (exists_mclass m).choose

theorem mrep_ne_zero (m : MClass) : mrep m ≠ 0 := (exists_mclass m).choose_spec.1

@[simp] theorem mclass_mrep (m : MClass) : mclass (mrep m) = m := (exists_mclass m).choose_spec.2

namespace MonomialFree

variable {b : ι → MClass}

theorem mono (h : MonomialFree K X) (hle : Y ≤ X) : MonomialFree K Y :=
  fun _ _ hm => h (fun i => hle (hm i))

theorem ai (h : MonomialFree K X) (hm : ∀ i, mclass (a i) ∈ X)
    (ha : LinearIndependent ℚ (mclass ∘ a)) : AlgebraicIndependent K a := by
  let e := (Equiv.ofInjective _ ha.injective).symm
  exact (algebraicIndependent_equiv e).mp (h (fun i => hm _) (ha.comp e e.injective))

theorem ai_iff (h : MonomialFree K X) (hm : ∀ i, mclass (a i) ∈ X) :
    AlgebraicIndependent K a ↔ LinearIndependent ℚ (mclass ∘ a) :=
  ⟨li_mclass_of_ai, h.ai hm⟩

theorem li_dlog (h : MonomialFree K X) (hm : ∀ i, b i ∈ X) (hb : LinearIndependent ℚ b) :
    LinearIndependent ℂ (dlog K ∘ b) := by
  have he : mclass ∘ (mrep ∘ b) = b := funext fun i => mclass_mrep _
  rw [← he, ← ai_iff_li_dlog, h.ai_iff, he]
  · exact hb
  simpa using hm

/-! ## Recognition by differential weights -/

private def WeightExtend (K : Type*) [Field K] [Algebra K ℂ] (X : Submodule ℚ MClass) : Prop :=
  ∀ g : MClass →ₗ[ℚ] ℂ, ∃ f : Ω[ℂ⁄K] →ₗ[ℂ] ℂ, ∀ m ∈ X, f (dlog K m) = g m

private theorem weight_span (hb : LinearIndependent ℂ (dlog K ∘ b))
    (hX : X ≤ Submodule.span ℚ (range b)) : WeightExtend K X := by
  intro g
  obtain ⟨f, hf⟩ := exists_linearMap hb (g ∘ b)
  let h := (f.restrictScalars ℚ).comp (dlog K)
  have hle : X ≤ LinearMap.ker (h - g) :=
    hX.trans (Submodule.span_le.mpr (range_subset_iff.mpr fun i => sub_eq_zero.mpr (hf i)))
  exact ⟨f, fun _ hm => sub_eq_zero.mp (hle hm)⟩

theorem extend_weight (h : MonomialFree K X) (g : MClass →ₗ[ℚ] ℂ) :
    ∃ f : Ω[ℂ⁄K] →ₗ[ℂ] ℂ, ∀ m ∈ X, f (dlog K m) = g m := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℚ (X : Set MClass)
  refine weight_span (h.li_dlog (fun m => ht m.2) hi) ?_ g
  rw [Subtype.range_coe, he, Submodule.span_eq]

theorem of_weight
    (h : ∀ g : MClass →ₗ[ℚ] ℂ, ∃ f : Ω[ℂ⁄K] →ₗ[ℂ] ℂ, ∀ m ∈ X, f (dlog K m) = g m) :
    MonomialFree K X := by
  intro I x hm hx
  rw [ai_iff_li_dlog, li_iff_dual]
  intro y
  obtain ⟨g, hg⟩ := exists_linearMap hx y
  obtain ⟨f, hf⟩ := h g
  exact ⟨f, fun i => (hf _ (hm i)).trans (hg i)⟩

theorem of_ai (ha : AlgebraicIndependent K a)
    (hX : X ≤ Submodule.span ℚ (range (mclass ∘ a))) : MonomialFree K X :=
  of_weight (weight_span (ai_iff_li_dlog.mp ha) hX)

theorem span (ha : AlgebraicIndependent K a) :
    MonomialFree K (Submodule.span ℚ (range (mclass ∘ a))) :=
  of_ai ha le_rfl

theorem weight (h : MonomialFree K X) (g : MClass →ₗ[ℚ] ℂ) :
    ∃ d : Derivation K ℂ ℂ, ∀ x, mclass x ∈ X → d x = g (mclass x) * x := by
  obtain ⟨f, hf⟩ := h.extend_weight g
  refine ⟨f.compDer (D K ℂ), fun x hx => ?_⟩
  change f (D K ℂ x) = _
  rw [← smul_dlog_mclass K x, map_smul, hf _ hx, smul_eq_mul, mul_comm]

end MonomialFree

/-! ## Separation of supports -/

/-- Span of all numbers with class in s. -/
def mSupported (K : Type*) [Field K] [Algebra K ℂ] (s : Set MClass) : Submodule K ℂ :=
  Submodule.span K (mclass ⁻¹' s)

theorem mem_mSupported {s : Set MClass} (hx : mclass x ∈ s) : x ∈ mSupported K s :=
  Submodule.subset_span hx

namespace MonomialFree

open Module.End in
theorem indep_support (h : MonomialFree K X) :
    iSupIndep fun m : X => mSupported K {m.val} := by
  classical
  have : CharZero K := CharZero.of_module ℂ
  refine iSupIndep_iff_supIndep.mpr fun s => Finset.supIndep_iff_disjoint_erase.mpr fun m _ => ?_
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun n : ↥(s.erase m) => n.val.val - m.val) (fun n =>
      sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp n.property).1 (Subtype.ext e)))
  obtain ⟨d, hd⟩ := h.weight ((Algebra.linearMap ℚ ℂ).comp f)
  let w (m : X) := algebraMap ℚ K (f m)
  have eig (m : X) : mSupported K {m.val} ≤ eigenspace d.toLinearMap (w m) := by
    refine Submodule.span_le.mpr fun x (hx : mclass x = m.val) => mem_eigenspace_iff.mpr ?_
    change d x = _
    rw [hd x (hx.symm ▸ m.property), hx, Algebra.smul_def]
    congr 1
    exact IsScalarTower.algebraMap_apply ℚ K ℂ (f m)
  refine (eigenspaces_iSupIndep d.toLinearMap (w m)).mono (eig m) ?_
  refine Finset.sup_le fun n hn => le_iSup₂_of_le (w n) ?_ (eig n)
  intro e
  exact hf ⟨n, hn⟩ (by rw [map_sub, sub_eq_zero]; exact (algebraMap ℚ K).injective e)

theorem disjoint_support (h : MonomialFree K X)
    {s t : Set MClass} (hs : s ⊆ X) (ht : t ⊆ X) (hst : Disjoint s t) :
    Disjoint (mSupported K s) (mSupported K t) := by
  have hb (s : Set MClass) (hs : s ⊆ X) :
      mSupported K s ≤ ⨆ m ∈ (Subtype.val : X → MClass) ⁻¹' s, mSupported K {m.val} :=
    Submodule.span_le.mpr fun x hx =>
      (le_iSup₂ (f := fun m : X => fun _ => mSupported K {m.val}) ⟨mclass x, hs hx⟩ hx)
        (mem_mSupported rfl)
  exact (h.indep_support.disjoint_biSup_biSup (hst.preimage _)).mono (hb s hs) (hb t ht)

theorem li (h : MonomialFree K X) (hm : ∀ i, mclass (a i) ∈ X)
    (hi : Function.Injective (mclass ∘ a)) (hne : ∀ i, a i ≠ 0) :
    LinearIndependent K a :=
  (h.indep_support.comp (show Function.Injective (fun i => (⟨_, hm i⟩ : X)) from
    fun _ _ e => hi (congrArg Subtype.val e))).linearIndependent _ (fun _ => mem_mSupported rfl) hne

theorem li_qbar_iff (h : MonomialFree qbar X) (hm : ∀ i, mclass (a i) ∈ X)
    (hne : ∀ i, a i ≠ 0) :
    LinearIndependent qbar a ↔ Function.Injective (mclass ∘ a) := by
  refine ⟨fun ha i j he => ?_, fun hi => h.li hm hi hne⟩
  obtain ⟨c, hc⟩ := (mclass_eq_mul (hne i) (hne j)).mp he
  by_contra ne
  apply ha.notMem_span i
  rw [hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, Ne.symm ne, rfl⟩)

/-- Each support cancels separately. -/
theorem support (h : MonomialFree K X) {s : Finset ι} {c : ι → K}
    (hm : ∀ i ∈ s, mclass (a i) ∈ X)
    (ha : ∑ i ∈ s, c i • a i = 0) (p : MClass → Prop) [DecidablePred p] :
    ∑ i ∈ s with p (mclass (a i)), c i • a i = 0 := by
  rw [← s.sum_filter_add_sum_filter_not (fun i => p (mclass (a i))), add_eq_zero_iff_eq_neg] at ha
  have hd := h.disjoint_support (s := {m ∈ X | p m}) (t := {m ∈ X | ¬p m})
    (fun _ hx => hx.1) (fun _ hx => hx.1) (disjoint_left.mpr (fun _ hx hy => hy.2 hx.2))
  refine Submodule.disjoint_def.mp hd _ ?_ ?_
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mem_mSupported ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    exact ⟨hm _ h1, h2⟩
  · rw [ha]
    refine neg_mem (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mem_mSupported ?_))
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact ⟨hm _ h1, h2⟩

end MonomialFree

theorem ne_zero_of_li_mclass (ha : LinearIndependent ℚ (mclass ∘ a)) (i : ι) : a i ≠ 0 :=
  fun he => ha.ne_zero i (by simp [he])

theorem mclass_eval_nat (ha : ∀ i, a i ≠ 0) (n : ι →₀ ℕ) :
    mclass (n.prod fun i k => a i ^ k) = Finsupp.linearCombination ℕ (mclass ∘ a) n := by
  rw [Finsupp.prod, mclass_prod (fun _ _ => pow_ne_zero _ (ha _))]
  simp only [mclass_pow]
  rfl

theorem injective_mclass_eval_nat (ha : LinearIndependent ℚ (mclass ∘ a)) :
    Function.Injective fun n : ι →₀ ℕ => mclass (n.prod fun i k => a i ^ k) := by
  simp_rw [mclass_eval_nat (ne_zero_of_li_mclass ha)]
  exact ha.restrict_scalars (R := ℕ) (by intro i j h; simpa using h)

theorem mclass_eval_int (ha : ∀ i, a i ≠ 0) (n : ι →₀ ℤ) :
    mclass (n.prod fun i k => a i ^ k) = Finsupp.linearCombination ℤ (mclass ∘ a) n := by
  rw [Finsupp.prod, mclass_prod (fun _ _ => zpow_ne_zero _ (ha _))]
  simp only [mclass_zpow]
  rfl

theorem injective_mclass_eval_int (ha : LinearIndependent ℚ (mclass ∘ a)) :
    Function.Injective fun n : ι →₀ ℤ => mclass (n.prod fun i k => a i ^ k) := by
  simp_rw [mclass_eval_int (ne_zero_of_li_mclass ha)]
  exact linearIndependent_rat_iff_int.mp ha

/-- For an independent family of classes, to show algebraic independence
it suffices to recognize linear independence in a multiplicative submonoid. -/
theorem ai_of_li_in {I : Type} {a : I → ℂ} (ha : LinearIndependent ℚ (mclass ∘ a))
    (S : Submonoid ℂ) (hm : ∀ i, a i ∈ S)
    (h : ∀ {J : Type} {x : J → ℂ}, (∀ j, x j ∈ S) → Function.Injective (mclass ∘ x) →
      (∀ j, x j ≠ 0) → LinearIndependent K x) : AlgebraicIndependent K a := by
  apply ai_iff_li_monomials.mpr
  exact h (fun _ => prod_mem fun i _ => pow_mem (hm i) _) (injective_mclass_eval_nat ha)
    (fun _ => Finsupp.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (ne_zero_of_li_mclass ha _))

namespace MonomialFree

theorem of_li_in (S : Submonoid ℂ) (hX : X ≤ Submodule.span ℚ (mclass '' (S : Set ℂ)))
    (h : ∀ {J : Type} {x : J → ℂ}, (∀ j, x j ∈ S) → Function.Injective (mclass ∘ x) →
      (∀ j, x j ≠ 0) → LinearIndependent K x) : MonomialFree K X := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℚ (mclass '' (S : Set ℂ))
  choose a hm ha using fun m : t => ht m.2
  have he' : mclass ∘ a = Subtype.val := funext ha
  rw [← he'] at hi
  apply of_ai (ai_of_li_in hi S hm h)
  rwa [he', Subtype.range_coe, he]

end MonomialFree

/-- Multiplicative monoid with classes in X (including zero). -/
def mMonoid (X : Submodule ℚ MClass) : Submonoid ℂ where
  carrier := mclass ⁻¹' X
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    by_cases h : x * y = 0
    · simp [h]
    have ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
    change mclass _ ∈ X
    rw [mclass_mul hx' hy']
    exact add_mem hx hy

theorem image_mMonoid (X : Submodule ℚ MClass) :
    mclass '' (mMonoid X : Set ℂ) = (X : Set MClass) :=
  image_preimage_eq _ (fun m => ⟨mrep m, mclass_mrep m⟩)

namespace MonomialFree

theorem of_li (h : ∀ {J : Type} {x : J → ℂ}, (∀ j, mclass (x j) ∈ X) →
    Function.Injective (mclass ∘ x) → (∀ j, x j ≠ 0) → LinearIndependent K x) :
    MonomialFree K X :=
  of_li_in (mMonoid X) (by rw [image_mMonoid, Submodule.span_eq]) h

/-! ## Rank calculus -/

theorem mem_acl_iff (h : MonomialFree K X) {s : Set ℂ}
    (hs : ∀ z ∈ s, mclass z ∈ X) (hx : mclass x ∈ X) :
    x ∈ (adjoin K s).acl ↔ mclass x ∈ Submodule.span ℚ (mclass '' s) := by
  refine ⟨fun hm => ?_, alg_of_mclass_mem_span⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun g hg => ?_
  obtain ⟨f, hf⟩ := h.extend_weight ((Algebra.linearMap ℚ ℂ).comp g)
  have hk : dSpan K s ≤ f.ker := by
    rw [dSpan_eq, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change f (dlog K (mclass y)) = 0
    rw [hf _ (hs y hy), LinearMap.comp_apply,
      (Submodule.mem_dualAnnihilator _).mp hg _ (Submodule.subset_span ⟨_, hy, rfl⟩), map_zero]
  have := hk ((dlog_mclass_mem K _).mpr (mem_dSpan.mpr hm))
  rw [LinearMap.mem_ker, hf _ hx] at this
  exact (map_eq_zero (algebraMap ℚ ℂ)).mp this

theorem trdeg_eq (h : MonomialFree K X) {s : Set ℂ}
    (hs : ∀ z ∈ s, mclass z ∈ X) :
    Algebra.trdeg K (adjoin K s) = Module.rank ℚ (Submodule.span ℚ (mclass '' s)) := by
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid K ℂ).exists_isBasis s
  have he : Submodule.span ℚ (mclass '' s) =
      Submodule.span ℚ (range (mclass ∘ (Subtype.val : t → ℂ))) := by
    rw [range_comp, Subtype.range_coe]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono ht.subset))
    rintro _ ⟨x, hx, rfl⟩
    apply (h.mem_acl_iff (fun _ hy => hs _ (ht.subset hy)) (hs x hx)).mp
    have hst := ht.subset_closure
    rw [matroid_closure] at hst
    exact hst hx
  rw [trdeg_adjoin_eq_cRk, ← ht.cardinalMk_eq_cRk, he]
  exact Cardinal.lift_injective (Module.Basis.span
    (li_mclass_of_ai (matroid_indep.mp ht.indep))).mk_eq_rank

theorem trdeg_eq_range (h : MonomialFree K X) (hm : ∀ i, mclass (a i) ∈ X) :
    Algebra.trdeg K (adjoin K (range a)) =
      Module.rank ℚ (Submodule.span ℚ (range (mclass ∘ a))) := by
  rw [range_comp, h.trdeg_eq]
  rintro _ ⟨i, rfl⟩
  exact hm i

end MonomialFree

/-! ## Monomial fields -/

/-- Relative algebraic closure of the field generated by representatives of X. -/
def mField (K : Type*) [Field K] [Algebra K ℂ] (X : Submodule ℚ MClass) :
    IntermediateField K ℂ :=
  (adjoin K (mMonoid X : Set ℂ)).acl

theorem mem_mField (hx : mclass x ∈ X) : x ∈ mField K X :=
  le_acl _ (subset_adjoin K _ hx)

theorem mField_mono (h : X ≤ Y) : mField K X ≤ mField K Y :=
  acl_mono (adjoin.mono _ _ _ (fun _ hz => h hz))

@[simp] theorem acl_mField (X : Submodule ℚ MClass) : (mField K X).acl = mField K X :=
  acl_acl _

variable {F L : IntermediateField K ℂ}

theorem mField_le : mField K X ≤ F.acl ↔ X ≤ mAlg F := by
  rw [mField, acl_le_acl, adjoin_le_iff]
  refine ⟨?_, fun h x hx => mem_acl.mpr (mclass_mem_alg.mp (h hx))⟩
  intro h m hm
  obtain ⟨x, _, rfl⟩ := exists_mclass m
  exact mclass_mem_alg.mpr (mem_acl.mp (h hm))

theorem mField_span (K : Type*) [Field K] [Algebra K ℂ] (s : Set ℂ) :
    mField K (Submodule.span ℚ (mclass '' s)) = (adjoin K s).acl := by
  refine le_antisymm (acl_le_acl.mpr (adjoin_le_iff.mpr ?_)) ?_
  · exact fun _ hx => alg_of_mclass_mem_span hx
  rw [← acl_mField, acl_le_acl, adjoin_le_iff, acl_mField]
  exact fun _ hx => mem_mField (Submodule.subset_span (mem_image_of_mem mclass hx))

theorem mField_span_range (K : Type*) [Field K] [Algebra K ℂ] (a : ι → ℂ) :
    mField K (Submodule.span ℚ (range (mclass ∘ a))) = (adjoin K (range a)).acl := by
  rw [range_comp, mField_span]

theorem mField_sup (X Y : Submodule ℚ MClass) :
    mField K (X ⊔ Y) = (mField K X ⊔ mField K Y).acl := by
  apply le_antisymm
  · rw [mField_le, sup_le_iff, ← mField_le, ← mField_le]
    exact ⟨le_sup_left.trans (le_acl _), le_sup_right.trans (le_acl _)⟩
  exact (acl_mono (sup_le (mField_mono le_sup_left) (mField_mono le_sup_right))).trans_eq
    (acl_mField _)

/-- Representatives of a basis. -/
theorem exists_mbasis (X : Submodule ℚ MClass) :
    ∃ (I : Type) (a : I → ℂ), LinearIndependent ℚ (mclass ∘ a) ∧
      (∀ i, mclass (a i) ∈ X) ∧ Submodule.span ℚ (range (mclass ∘ a)) = X := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℚ (X : Set MClass)
  refine ⟨t, fun i => mrep i, ?_⟩
  rw [show mclass ∘ (fun i : t => mrep i) = Subtype.val from
    funext fun i => mclass_mrep i, Subtype.range_coe, he, Submodule.span_eq]
  exact ⟨hi, fun i => (mclass_mrep i).symm ▸ ht i.2, rfl⟩

namespace MonomialFree

theorem mono_base (h : MonomialFree L X) (hf : F ≤ L.acl) : MonomialFree F X :=
  fun _ _ hm hi => (ai_acl_iff.mpr (h hm hi)).mono_base hf

theorem acl (h : MonomialFree F X) : MonomialFree F.acl X :=
  h.mono_base le_rfl

theorem sup (hX : MonomialFree K X) (hY : MonomialFree (mField K X) Y) :
    MonomialFree K (X ⊔ Y) := by
  obtain ⟨_, a, ha, ham, hae⟩ := exists_mbasis X
  obtain ⟨_, b, hb, hbm, hbe⟩ := exists_mbasis Y
  have hi : AlgebraicIndependent K (Sum.elim a b) :=
    ai_sum_iff.mpr ⟨hX.ai ham ha, (hY.ai hbm hb).mono_base
      (adjoin_le_iff.mpr (range_subset_iff.mpr (fun i => mem_mField (ham i))))⟩
  apply of_ai hi
  rw [range_comp, Set.Sum.elim_range, image_union, ← range_comp, ← range_comp,
    Submodule.span_union, hae, hbe]

theorem sup_span_singleton (h : MonomialFree K X)
    (hx : x ∈ mField K X → mclass x ∈ X) :
    MonomialFree K (X ⊔ Submodule.span ℚ {mclass x}) := by
  by_cases hm : x ∈ mField K X
  · exact h.mono (sup_le le_rfl (Submodule.span_le.mpr (singleton_subset_iff.mpr (hx hm))))
  · have ht : AlgebraicIndependent (mField K X) (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr (by rwa [Transcendental, ← mem_acl, acl_mField])
    exact h.sup (of_ai ht (Submodule.span_mono (singleton_subset_iff.mpr ⟨(),rfl⟩)))

theorem change_base (h : MonomialFree K (X ⊔ Y)) (hd : Disjoint X Y) :
    MonomialFree (mField K X) Y := by
  obtain ⟨_, a, ha, ham, hae⟩ := exists_mbasis X
  intro I b hbm hb
  rw [← hae, mField_span_range, ai_acl_iff]
  have hd' : Disjoint (Submodule.span ℚ (range (mclass ∘ a)))
      (Submodule.span ℚ (range (mclass ∘ b))) :=
    hd.mono hae.le (Submodule.span_le.mpr (range_subset_iff.mpr hbm))
  have hi : AlgebraicIndependent K (Sum.elim a b) := by
    refine h.ai ?_ (linearIndependent_sum.mpr ⟨ha, hb, hd'⟩)
    rintro (i | j)
    · exact Submodule.mem_sup_left (ham i)
    · exact Submodule.mem_sup_right (hbm j)
  exact (ai_sum_iff.mp hi).2

theorem disjoint_mAlg (h : MonomialFree K X) : Disjoint X (mAlg K) := by
  refine Submodule.disjoint_def.mpr fun m hx hy => ?_
  obtain ⟨x, -, rfl⟩ := exists_mclass m
  have hr := h.mem_acl_iff (s := ∅) (by simp) hx
  rw [adjoin_empty, acl_bot, mem_algebraicClosure_iff, image_empty,
    Submodule.span_empty, Submodule.mem_bot] at hr
  exact hr.mp (mclass_mem_alg.mp hy)

/-- Closure preserves intersections inside a free space. -/
theorem mField_inf (h : MonomialFree K (X ⊔ Y)) :
    mField K (X ⊓ Y) = mField K X ⊓ mField K Y := by
  have hX : mField K (X ⊓ Y) ≤ mField K X := mField_mono inf_le_left
  have hY : mField K (X ⊓ Y) ≤ mField K Y := mField_mono inf_le_right
  suffices RelAD (mField K (X ⊓ Y)) (mField K Y) (mField K X) by
    have hi := this.symm.inf_le
    rw [sup_of_le_right hX, sup_of_le_right hY, acl_mField, acl_mField, acl_mField] at hi
    exact le_antisymm (le_inf hX hY) hi
  obtain ⟨C, hC⟩ := (X ⊓ Y).exists_isCompl
  have he : (X ⊓ Y) ⊔ (C ⊓ Y) = Y := by
    rw [← sup_inf_assoc_of_le C inf_le_right, hC.sup_eq_top, top_inf_eq]
  have hd : Disjoint X (C ⊓ Y) := by
    rw [disjoint_iff, inf_comm C, ← inf_assoc, hC.inf_eq_bot]
  obtain ⟨_, a, ha, ham, hae⟩ := exists_mbasis (C ⊓ Y)
  have hf := (h.mono (sup_le_sup le_rfl inf_le_right)).change_base hd
  refine RelAD.of_ai (a := a) ?_ ?_
  · rw [sup_of_le_right hX]; exact hf.ai ham ha
  · refine (mField_mono he.ge).trans ?_
    rw [mField_sup, acl_le_acl, adjoinSet_eq, ← hae, mField_span_range]
    exact sup_le (le_sup_left.trans (le_acl _)) (acl_mono le_sup_right)

end MonomialFree

/-! ## Rational functions -/

variable {s : Set ℂ}

theorem shifted_support (x : ℂ) {L : Submodule ℤ MClass}
    (hs : ∀ z ∈ s, mclass z ∈ L) (hy : y ∈ Algebra.adjoin K s) :
    x * y ∈ mSupported K {m | m - mclass x ∈ L} := by
  let U := mSupported K {m | m - mclass x ∈ L}
  suffices Subalgebra.toSubmodule (Algebra.adjoin K s) ≤ U.comap (LinearMap.mulLeft K x)
    from this hy
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  change x * z ∈ U
  by_cases h : x * z = 0
  · rw [h]; exact zero_mem _
  apply mem_mSupported
  obtain ⟨hx, hz'⟩ := mul_ne_zero_iff.mp h
  rw [mclass_mul hx hz', mem_ofPred, add_sub_cancel_left]
  clear hx h
  induction hz using Submonoid.closure_induction with
  | mem z hz => exact hs z hz
  | one => rw [mclass_one]; exact zero_mem _
  | mul a b _ _ ha hb =>
    obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hz'
    rw [mclass_mul ha' hb']
    exact add_mem (ha ha') (hb hb')

theorem MonomialFree.int_span (h : MonomialFree K X)
    (hs : ∀ z ∈ s, mclass z ∈ X) (hx : mclass x ∈ X) (hm : x ∈ adjoin K s) :
    mclass x ∈ Submodule.span ℤ (mclass '' s) := by
  by_cases h0 : x = 0
  · rw [h0, mclass_zero]; exact zero_mem _
  let L := Submodule.span ℤ (mclass '' s)
  have hL : L ≤ X.restrictScalars ℤ := Submodule.span_le.mpr (by
    rintro _ ⟨_, hz, rfl⟩; exact hs _ hz)
  have hs' (z : ℂ) (hz : z ∈ s) : mclass z ∈ L :=
    Submodule.subset_span (mem_image_of_mem mclass hz)
  by_contra hn
  let S (x : ℂ) := {m | m - mclass x ∈ L}
  have hS (x : ℂ) (hx : mclass x ∈ X) : S x ⊆ X := fun y hy =>
    sub_add_cancel y (mclass x) ▸ X.add_mem (hL hy) hx
  have hd : Disjoint (S 1) (S x) := by
    apply disjoint_left.mpr
    intro m (h1 : m - mclass 1 ∈ L) h2
    rw [mclass_one, sub_zero] at h1
    exact hn (sub_sub_cancel m (mclass x) ▸ L.sub_mem h1 h2)
  obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp hm
  have ⟨ha0, hb0⟩ := div_ne_zero_iff.mp (e ▸ h0 : a / b ≠ 0)
  refine ha0 (Submodule.disjoint_def.mp (h.disjoint_support (hS _ (by simp)) (hS _ hx) hd)
    _ (one_mul a ▸ shifted_support 1 hs' ha) ?_)
  exact (eq_div_iff hb0).mp e ▸ shifted_support x hs' hb

theorem adjoin_of_int_span (hx : mclass x ∈ Submodule.span ℤ (mclass '' s)) :
    x ∈ adjoin qbar s := by
  by_cases h : x = 0
  · rw [h]; exact zero_mem _
  let S : Subgroup ℂˣ :=
    { carrier := {u | (u : ℂ) ∈ adjoin qbar s}
      one_mem' := one_mem (adjoin qbar s)
      mul_mem' := fun ha hb => (adjoin qbar s).mul_mem ha hb
      inv_mem' := by
        intro u hu
        change (↑(u⁻¹) : ℂ) ∈ adjoin qbar s
        rw [Units.val_inv_eq_inv_val]
        exact (adjoin qbar s).inv_mem hu }
  have hle : MClass.generated s ≤ S :=
    sup_le (fun u hu => (adjoin qbar s).algebraMap_mem
      ⟨u, (MClass.mem_algebraicUnits u).mp hu⟩)
      ((Subgroup.closure_le _).mpr (fun _ hu => subset_adjoin qbar s hu))
  exact @hle (Units.mk0 x h) (MClass.mem_generated_iff.mpr hx)

theorem MonomialFree.mem_adjoin_iff (h : MonomialFree qbar X)
    (hs : ∀ z ∈ s, mclass z ∈ X) (hx : mclass x ∈ X) :
    x ∈ adjoin qbar s ↔ mclass x ∈ Submodule.span ℤ (mclass '' s) :=
  ⟨h.int_span hs hx, adjoin_of_int_span⟩

end OAI.NumberTheory.Transcendence.Exponential
