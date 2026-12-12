module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSParam
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Generic slices for families of classes with polynomial motions

Purely finite-dimensional corollary of Baire category and Chevalley. Given a family of classes
admitting polynomial motions whose tangent vectors span the indicated spaces, and these accounting for
an analytic tangent bound, if there are infinitely many classes then there are infinitely
many distinct classes with representatives in a common transverse affine slice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

open Function

namespace Transversal

section generic
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem generic_nonzero {f : X → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    {a : X} (ha : f a ≠ 0) :
    ∀ᶠ x in residual X, ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have ho : IsOpen {x | f x ≠ 0} := isOpen_ne_fun hc continuous_const
  have hd : Dense {x | f x ≠ 0} := fun x => mem_closure_iff_frequently.mpr fun h => by
    apply ha
    have H : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf x
    exact H.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x) (h.mono fun _ => not_not.mp) (Set.mem_univ _)
  exact mem_of_superset (residual_of_dense_open ho hd) fun _ hx => ho.eventually_mem hx

theorem generic_surjective
    [AddCommGroup Y] [Module ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (f : X → Y →ₗ[ℂ] Z) (hf : ∀ v x, AnalyticAt ℂ (fun t => f t v) x)
    {a : X} (ha : Surjective (f a)) :
    ∀ᶠ x in residual X, ∀ᶠ y in 𝓝 x, Surjective (f y) := by
  obtain ⟨g, hg⟩ := (f a).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ha)
  have H (x : X) : AnalyticAt ℂ (fun t => LinearMap.det (f t ∘ₗ g)) x := by
    let b := Module.finBasis ℂ Z
    simp_rw [← LinearMap.det_toMatrix b]
    refine analyticAt_det _ (fun i j => ?_)
    simp_rw [LinearMap.toMatrix_apply]
    exact ((b.coord i).toContinuousLinearMap.analyticAt _).comp (hf (g (b j)) x)
  refine (generic_nonzero H (a := a) (by simp [hg])).mono (fun x hx => ?_)
  refine hx.mono (fun y hy => ?_)
  have u := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have h : Surjective (f y ∘ₗ g) := ((Module.End.isUnit_iff _).mp u).2
  exact Surjective.of_comp (g := g) h

end generic

section polynomial
open Groups
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem denseRange {f : (ι → ℂ) → (κ → ℂ)}
    (hf : Regular f) {b : κ → ℂ} (hb : Set.range f ∈ 𝓝 b) :
    DenseRange f := by
  have ana {g : (κ → ℂ) → ℂ} (hg : Regular g) : AnalyticOnNhd ℂ g Set.univ := by
    obtain ⟨p, hp⟩ := regular_pi_complex_iff.mp hg
    rw [← funext hp]
    exact AnalyticOnNhd.eval_mvPolynomial p
  have hd : zClosure (Set.range f) = Set.univ := by
    refine Set.eq_univ_of_forall (fun y => mem_zClosure_iff_regular.mpr (fun g hg h => ?_))
    exact (ana hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ b) (mem_of_superset hb (fun z hz => h z hz)) (Set.mem_univ _)
  obtain ⟨u, ho, hd, hs⟩ := hf.zConstructible_range.exists_dense_open hd
  obtain ⟨y, hy⟩ : u.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    Set.univ_nonempty.ne_empty (by rw [← hd, h, zClosure_empty])
  obtain ⟨g, hy, h⟩ := ho.exists_coord hy
  have gn := generic_nonzero (fun x => ana (regular_coord g) x (Set.mem_univ _)) hy
  exact dense_of_mem_residual (gn.mono fun _ hh => hs (h hh.self_of_nhds))

private theorem generic_lift {f : (ι → ℂ) → (κ → ℂ)}
    (hf : Regular f) (hfa : ∀ t, AnalyticAt ℂ f t)
    (p : MvPolynomial ι ℂ) {a} (ha : Surjective (fderiv ℂ f a))
    (hp : p.eval a ≠ 0) :
    ∀ᶠ y in residual (κ → ℂ), ∃ t, f t = y ∧ p.eval t ≠ 0 ∧ Surjective (fderiv ℂ f t) := by
  let S := {t | p.eval t ≠ 0 ∧ Surjective (fderiv ℂ f t)}
  have sub {t} (h : Surjective (fderiv ℂ f t)) : map f (𝓝 t) = 𝓝 (f t) :=
    (hfa t).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr h)
  have hden := denseRange hf (b := f a) (by rw [← sub ha]; exact range_mem_map)
  have hd : Dense (interior S) := by
    have gp := generic_nonzero
      (fun t => AnalyticOnNhd.eval_mvPolynomial p t (Set.mem_univ _)) hp
    have gs := generic_surjective (fun t => (fderiv ℂ f t).toLinearMap)
      (fun v t => ((ContinuousLinearMap.apply ℂ (κ → ℂ) v).analyticAt _).comp (hfa t).fderiv) ha
    exact dense_of_mem_residual ((gp.and gs).mono fun _ h =>
      mem_interior_iff_mem_nhds.mpr (h.1.and h.2))
  have ho : IsOpen (f '' interior S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    rw [← sub (interior_subset ht).2]
    exact image_mem_map (isOpen_interior.mem_nhds ht)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hfa t).continuousAt
  filter_upwards [residual_of_dense_open ho (hden.dense_image hc hd)]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, rfl, show t ∈ S from interior_subset ht⟩

end polynomial

theorem finite_residual {X Q : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (s : X → Set Q) (h : ∀ x, (s x).Finite) :
    {q | ∀ᶠ x in residual X, q ∈ s x}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  have hr : ∀ᶠ x in residual X, ∀ i, (e i).val ∈ s x :=
    eventually_countable_forall.mpr (fun i => (e i).property)
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hr).nonempty
  exact (Set.infinite_range_of_injective (Subtype.val_injective.comp e.injective))
    ((h x).subset (Set.range_subset_iff.mpr hx))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

open Module

theorem generic_projection (W : Submodule ℂ E) {n : ℕ} (h : finrank ℂ W = n) :
    ∀ᶠ A in residual (E →L[ℂ] (Fin n → ℂ)), Surjective (A.toLinearMap ∘ₗ W.subtype) := by
  subst n
  let b := (finBasis ℂ W).equivFun
  obtain ⟨A, hA⟩ := b.toLinearMap.exists_extend
  have ha : Surjective (A.toContinuousLinearMap.toLinearMap ∘ₗ W.subtype) := by
    change Surjective (A ∘ₗ W.subtype)
    rw [hA]
    exact b.surjective
  exact (generic_surjective
    (fun B : E →L[ℂ] (Fin _ → ℂ) => B.toLinearMap ∘ₗ W.subtype)
    (fun v B => (ContinuousLinearMap.apply ℂ (Fin _ → ℂ) v.val).analyticAt B) ha).mono
    (fun _ => Eventually.self_of_nhds)

variable {U : Set E} {W : E → Submodule ℂ E} {R : E → E → Prop}

/-- Any analytic motion in the parameter set has derivative within the specified tangent. -/
def TangentBound (U : Set E) (W : E → Submodule ℂ E) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : (ι → ℂ) → E} {a}, AnalyticAt ℂ f a →
    (∀ᶠ t in 𝓝 a, f t ∈ U) → ∀ v, fderiv ℂ f a v ∈ W (f a)

/-- Points where the affine slice is transverse to specified tangent (zero intersection). -/
def locus (U : Set E) (W : E → Submodule ℂ E) {n : ℕ}
    (A : E →L[ℂ] (Fin n → ℂ)) (y : Fin n → ℂ) : Set E :=
  {x ∈ U | A x = y ∧ ∀ v ∈ W x, A v = 0 → v = 0}

theorem generic_slice
    (mot : Motions U R W) (tan : TangentBound U W)
    {x} (hx : x ∈ U) {n : ℕ} (hd : finrank ℂ (W x) = n)
    (hmax : ∀ z ∈ U, R x z → finrank ℂ (W z) ≤ n) :
    ∀ᶠ A in residual (E →L[ℂ] (Fin n → ℂ)),
      ∀ᶠ y in residual (Fin n → ℂ), ∃ z ∈ locus U W A y, R x z := by
  obtain ⟨ι, _, p, a, f, poly, -, hp, hmot, hr⟩ := mot x hx
  filter_upwards [generic_projection _ hd] with A hA
  have reg : Groups.Regular (A ∘ f) :=
    Groups.regular_pi fun i =>
      Groups.regular_pi_complex_iff.mpr (poly (LinearMap.proj i ∘ₗ A.toLinearMap))
  have hf (t) : AnalyticAt ℂ f t := by
    let b := finBasis ℂ E
    have hf : f = (fun s => ∑ i, b.coord i (f s) • b i) :=
      funext fun s => (b.sum_repr (f s)).symm
    rw [hf]
    refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
    obtain ⟨p, hp⟩ := poly (b.coord i)
    simp_rw [← hp]
    exact (AnalyticOnNhd.eval_mvPolynomial p _ (Set.mem_univ _)).smul analyticAt_const
  have chain (s v) : fderiv ℂ (A ∘ f) s v = A (fderiv ℂ f s v) := by
    rw [fderiv_comp _ A.differentiableAt (hf s).differentiableAt, A.fderiv]
    rfl
  have ha : Surjective (fderiv ℂ (A ∘ f) a) := by
    rintro y
    obtain ⟨w, rfl⟩ := hA y
    obtain ⟨v, hv : fderiv ℂ f a _ = _⟩ := hr w.property
    exact ⟨v, by rw [chain, hv]; rfl⟩
  filter_upwards [generic_lift reg (fun t => (A.analyticAt _).comp (hf t)) p ha hp]
  rintro y ⟨t, he, ht, hs⟩
  obtain ⟨hU, hR⟩ := hmot t ht
  refine ⟨_, ⟨hU, he, ?_⟩, hR⟩
  have hu : ∀ᶠ s in 𝓝 t, f s ∈ U := by
    filter_upwards [(AnalyticOnNhd.eval_mvPolynomial p t (Set.mem_univ _)).continuousAt.eventually_ne ht]
      with s h
    exact (hmot s h).1
  have sur : Surjective (A.toLinearMap ∘ₗ (W (f t)).subtype) := by
    intro b
    obtain ⟨v, rfl⟩ := hs b
    exact ⟨⟨_, tan (hf t) hu v⟩, (chain t v).symm⟩
  have eqn : finrank ℂ (W (f t)) = finrank ℂ (Fin n → ℂ) :=
    le_antisymm (by simpa using hmax _ hU hR)
      (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqn).mpr sur
  intro v hv he
  exact congrArg Subtype.val (show (⟨v,hv⟩ : W (f t)) = 0 from inj (by rw [map_zero]; exact he))

theorem finite_classes
    (rel : Equivalence (fun x y : U => R x y))
    (mot : Motions U R W) (tan : TangentBound U W)
    (h : ∀ (n : ℕ) (A : E →L[ℂ] (Fin n → ℂ)) y, (locus U W A y).Finite) :
    ∃ S ⊆ U, S.Finite ∧ ∀ x ∈ U, ∃ y ∈ S, R x y := by
  let r : Setoid U := ⟨_, rel⟩
  let q := Quotient.mk r
  suffices Finite (Quotient r) by
    refine ⟨Set.range fun c : Quotient r => c.out.val, ?_, Set.finite_range _, ?_⟩
    · exact Set.range_subset_iff.mpr (fun c => c.out.property)
    · intro x hx
      let c := q ⟨x, hx⟩
      exact ⟨c.out, ⟨c, rfl⟩, Quotient.exact (show q ⟨x,hx⟩ = _ from c.out_eq.symm)⟩
  let slice (n : ℕ) (A : E →L[ℂ] (Fin n → ℂ)) (y : Fin n → ℂ) :=
    q '' (Subtype.val ⁻¹' locus U W A y)
  have hf (n : ℕ) := finite_residual _ (fun A => finite_residual (slice n A) (fun y =>
    ((h n A y).preimage Subtype.val_injective.injOn).image q))
  refine Set.finite_univ_iff.mp (((Set.finite_Iic (finrank ℂ E)).biUnion
    (fun n _ => hf n)).subset (fun c _ => ?_))
  let S := (fun x : U => finrank ℂ (W x)) '' {x | q x = c}
  have hs : S ⊆ Set.Iic (finrank ℂ E) :=
    Set.image_subset_iff.mpr fun x _ => (W x).finrank_le
  obtain ⟨n, ⟨x, hx, hd⟩, hm⟩ := S.exists_max_image id ((Set.finite_Iic _).subset hs)
    ⟨_, c.out, c.out_eq, rfl⟩
  have eqn (z : U) (hz : R x z) : q z = c :=
    Eq.trans (show q x = q z from Quotient.sound hz).symm hx
  have gen := generic_slice mot tan x.property hd (fun z hz he => hm _ ⟨⟨z,hz⟩, eqn _ he, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨n, hs ⟨x,hx,hd⟩, gen.mono fun A hA => hA.mono ?_⟩
  rintro y ⟨z,hz,he⟩
  exact ⟨⟨z,hz.1⟩, hz, eqn _ he⟩

end Transversal

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
