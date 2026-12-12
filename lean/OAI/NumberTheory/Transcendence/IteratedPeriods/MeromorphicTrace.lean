module

public import OAI.NumberTheory.Transcendence.Fields.Core
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Order.Filter.Cocardinal
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Convex
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.ConvergentExtensions

/-!
# Meromorphic traces of algebraic tuples

A generic point on a logarithmic lift has the same polynomial relations
as the Laurent series of the disk. For a tuple algebraic over that
point, a power cover gives meromorphic traces whose joint evaluations
are conjugate over the algebraic numbers.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter MvPolynomial LaurentSeries IntermediateField BoundaryDisk Monodromy
open scoped _root_.Topology

local notation "L" => ℂ⸨X⸩

variable {ι : Type}

private lemma hasSumAt_aeval {s : ι → L} {a : ℂ} {u : ι → ℂ}
    (ha : a ≠ 0) (h : ∀ i, (s i).HasSumAt a (u i)) (p : MvPolynomial ι qbar) :
    HasSumAt (aeval s p) a (aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C => rw [aeval_C, aeval_C]; exact HasSumAt.C _
  | add _ _ f g => rw [map_add, map_add]; exact f.add g
  | mul_X _ i f => rw [map_mul, map_mul, aeval_X, aeval_X]; exact f.mul (h i) ha

/-- Generic evaluation. -/
private lemma eventually_aeval_eq_zero_iff [Finite ι] {s : ι → L} {f : ℂ → ι → ℂ}
    (h : ∀ i, (s i).AtZero (fun a => f a i)) :
    ∀ᶠ z in highIm ⊓ cocountable, ∀ p : MvPolynomial ι qbar,
      aeval (f (diskParameter z)) p = 0 ↔ aeval s p = 0 := by
  have ev : ∀ᶠ a in 𝓝[≠] (0 : ℂ), a ≠ 0 ∧
      (∀ i, (s i).HasSumAt a (f a i)) ∧ ∀ i, AnalyticAt ℂ (fun x => f x i) a :=
    (eventually_mem_nhdsWithin).and ((eventually_all.mpr h).and
      (eventually_all.mpr fun i => (h i).meromorphicAt.eventually_analyticAt))
  obtain ⟨b, _, hb⟩ := high_basis.eventually_iff.mp (tendsto_q.eventually ev)
  let U := {z : ℂ | b < z.im}
  have big : U ∈ highIm := high_basis.mem_of_mem (show True from trivial)
  have an i : AnalyticOnNhd ℂ (fun x => f (diskParameter x) i) U :=
    fun x hx => ((hb hx).2.2 i).comp (Function.Periodic.differentiable_qParam.analyticAt _)
  let P := {p : MvPolynomial ι qbar // aeval s p ≠ 0}
  let exc (p : P) := {z | aeval (f (diskParameter z)) p.1 = 0} ∩ U
  have small (p : P) : (exc p).Countable := by
    have hz : AtZero (aeval s p.1) (fun a => aeval (f a) p.1) :=
      ev.mono fun _ e => hasSumAt_aeval e.1 e.2.1 _
    obtain ⟨x, ne, hx⟩ := ((tendsto_q.eventually (hz.eventually_ne p.property)).and big).exists
    exact (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin
        ((AnalyticOnNhd.aeval_mvPolynomial an p.1).preimage_zero_mem_codiscreteWithin ne hx
          ⟨⟨_, hx⟩, (convex_halfSpace_im_gt b).isPreconnected⟩))
  have : Countable qbar :=
    show (qbar : Set ℂ).Countable from
      (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx
  have : Countable (MvPolynomial ι qbar) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have good : (⋃ p, exc p)ᶜ ∈ cocountable := by
    rw [mem_cocountable, compl_compl]; exact Set.countable_iUnion small
  filter_upwards [mem_inf_of_left big, mem_inf_of_right good] with z hz hg p
  refine ⟨fun e => by_contra fun ne => hg (Set.mem_iUnion.mpr ⟨⟨p, ne⟩, e, hz⟩), ?_⟩
  intro zero
  have series := hasSumAt_aeval (hb hz).1 (hb hz).2.1 p
  rw [zero] at series
  exact series.unique HasSumAt.zero

private lemma exists_adjoinAlgHom_of_aeval_eq_zero_iff {K E : Type} [Field K] [Field E] [Algebra K E]
    {B : Type} [Field B] [Algebra K B]
    {x : ι → E} {y : ι → B}
    (h : ∀ p : MvPolynomial ι K, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ f : Algebra.adjoin K (Set.range x) →ₐ[K] B,
      Function.Injective f ∧ ∀ i, f (⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩) = y i := by
  let A := Algebra.adjoin K (Set.range x)
  let f : MvPolynomial ι K →ₐ[K] A :=
    (aeval x).codRestrict A fun p => (aeval_range x).le ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨p, hp⟩ := (aeval_range x).ge a.property
    exact ⟨p, Subtype.ext hp⟩
  let g := f.liftOfSurjective hf (aeval y) fun p hp =>
    (h p).mp (congrArg Subtype.val (show f p = 0 from hp))
  have he (p) : g (f p) = aeval y p := AlgHom.liftOfSurjective_apply ..
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨p, rfl⟩ := hf a
    rw [he]
    exact fun hp => Subtype.ext ((h p).mpr hp)
  refine ⟨g, hg, fun i => ?_⟩
  have eq : f (X i) = ⟨_, Algebra.subset_adjoin (Set.mem_range_self i)⟩ :=
    Subtype.ext (aeval_X x i)
  rw [← eq, he, aeval_X]

private lemma exists_fractionField_extension {K A B : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Field B] [Algebra K B]
    (C : Type) [Field C] [Algebra K C] [Algebra A C] [IsScalarTower K A C] [IsFractionRing A C]
    (f : A →ₐ[K] B) (hf : Function.Injective f) :
    ∃ g : C →ₐ[K] B, ∀ a, g (algebraMap A C a) = f a :=
  ⟨IsFractionRing.liftAlgHom hf, IsFractionRing.lift_algebraMap hf⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma exists_adjoinFieldHom_of_aeval_eq_zero_iff {K E : Type} [Field K] [Field E] [Algebra K E]
    {B : Type} [Field B] [Algebra K B]
    {x : ι → E} {y : ι → B}
    (h : ∀ p : MvPolynomial ι K, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ f : adjoin K (Set.range x) →ₐ[K] B,
      ∀ i, f (⟨x i, subset_adjoin _ _ (Set.mem_range_self _)⟩) = y i := by
  obtain ⟨g, hg, he⟩ := exists_adjoinAlgHom_of_aeval_eq_zero_iff h
  obtain ⟨σ,e⟩ := exists_fractionField_extension (adjoin K (Set.range x)) g hg
  exact ⟨σ, fun i => (e _).trans (he i)⟩

private lemma converges_of_mem_adjoin {x : ι → ℂ}
    (f : adjoin qbar (Set.range x) →ₐ[qbar] L)
    (h : ∀ i, (f ⟨_, subset_adjoin _ _ (Set.mem_range_self i)⟩).Converges)
    (a) : (f a).Converges := by
  rcases a with ⟨a, ha⟩
  change f ⟨a, ha⟩ ∈ convergentField
  induction ha using adjoin_induction with
  | mem _ e => obtain ⟨i,rfl⟩ := e; exact h i
  | algebraMap b =>
    change f (algebraMap _ _ b) ∈ _
    rw [f.commutes]
    exact (AtZero.C _).converges
  | add _ _ _ _ hx hy =>
    simpa only [← map_add] using! convergentField.add_mem hx hy
  | mul _ _ _ _ hx hy =>
    simpa only [← map_mul] using! convergentField.mul_mem hx hy
  | inv _ _ hx =>
    simpa only [← map_inv₀] using! convergentField.inv_mem hx

private lemma eventually_exists_conjugacy_of_atZero [Finite ι] {k : Type} [Field k] [Algebra qbar k]
    (j : k →ₐ[qbar] ℂ) (g : k →ₐ[qbar] L) (x : ι → k) (f : ℂ → ι → ℂ)
    (h : ∀ i, AtZero (g (x i)) (fun a => f a i)) :
    ∀ᶠ z in highIm ⊓ cocountable, ∃ σ : ℂ ≃ₐ[qbar] ℂ, ∀ i, σ (j (x i)) = f (diskParameter z) i := by
  filter_upwards [eventually_aeval_eq_zero_iff h] with z hz
  have r (p : MvPolynomial ι qbar) :
      aeval (j ∘ x) p = 0 ↔ aeval (f (diskParameter z)) p = 0 := by
    rw [hz p]
    simp only [Function.comp_def]
    rw [← comp_aeval, ← comp_aeval, AlgHom.comp_apply, AlgHom.comp_apply, map_eq_zero, map_eq_zero g]
  obtain ⟨φ, e⟩ := exists_adjoinFieldHom_of_aeval_eq_zero_iff r
  obtain ⟨σ, e'⟩ := Fields.exists_extend_adjoin (Set.finite_range _) φ
  exact ⟨σ, fun i => (e' _).trans (e i)⟩

/-- Given a highIm generic value x and another tuple y algebraic over
it, trace y holomorphically (meromorphic at the puncture) simultaneously
after a power covering. -/
public theorem eventually_exists_meromorphic_trace [Finite ι] (f : ℂ → ι → ℂ)
    (m : ∀ i, MeromorphicAt (fun a => f a i) 0) :
    ∀ᶠ z₀ in highIm ⊓ cocountable, ∀ {κ : Type} [Finite κ] (y : κ → ℂ),
      (∀ i, y i ∈ (adjoin qbar (Set.range (f (diskParameter z₀)))).acl) →
      ∃ (d : ℕ+) (g : ℂ → κ → ℂ), (∀ i, MeromorphicAt (fun a => g a i) 0) ∧
        ∀ᶠ z in highIm ⊓ cocountable, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
          (∀ i, σ (f (diskParameter z₀) i) = f (diskParameter (d.val * z)) i) ∧
          ∀ i, σ (y i) = g (diskParameter z) i := by
  choose s hs using fun i => exists_atZero (m i)
  filter_upwards [eventually_aeval_eq_zero_iff hs] with z₀ hz κ _ y hy
  let k := adjoin qbar (Set.range (f (diskParameter z₀)))
  let E := adjoin k (Set.range y)
  have : FiniteDimensional k E := finiteDimensional_adjoin
    (Set.forall_mem_range.mpr (fun i => (mem_acl.mp (hy i)).isIntegral))
  obtain ⟨u, hu⟩ := exists_adjoinFieldHom_of_aeval_eq_zero_iff hz
  obtain ⟨d, v, hv, h⟩ := MumfordTate.Laurent.exists_convergent_extension_after_expand k E u.toRingHom
    (converges_of_mem_adjoin u (fun i => by rw [hu]; exact (hs i).converges))
  let t : E →ₐ[qbar] L := ⟨v, fun a => by
    change v _ = _
    rw [IsScalarTower.algebraMap_apply qbar k E, h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      u.commutes]
    exact expand_C ..⟩
  let x i := algebraMap k E ⟨_, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let y' (i : κ) : E := ⟨_, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let g a i := (t (y' i)).sumAt a
  refine ⟨d, g, fun i => (hv _).atZero.meromorphicAt, ?_⟩
  let both a := Sum.elim (f (a ^ d.val)) (g a)
  have both_exp (i) : AtZero (t (Sum.elim x y' i)) (fun a => both a i) := by
    cases i with
    | inl i =>
      change AtZero (v (algebraMap k E _)) _
      rw [h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hu]
      exact MumfordTate.Laurent.atZero_expand (hs i) d
    | inr i => exact (hv _).atZero
  filter_upwards [eventually_exists_conjugacy_of_atZero ((E.val).restrictScalars qbar) t _ both both_exp]
  rintro z ⟨σ, e⟩
  refine ⟨σ, fun i => ?_, fun i => e (.inr i)⟩
  have qd : diskParameter (d.val * z) = diskParameter z ^ d.val := by
    simp only [diskParameter,qCover,Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [qd]
  exact e (.inl i)

end OAI.NumberTheory.Transcendence.IteratedPeriods
