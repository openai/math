module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.AddCharacter
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A Poisson summation lemma for a cocompact lattice

Determine a continuous periodization by its Fourier coefficients, assuming
summability on the character side and given characters separating lattice cosets.
This does not require identifying measures or the full dual group.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OAI.NumberTheory.Langlands

namespace Poisson

open MeasureTheory.Langlands

open scoped Pointwise

variable {G I : Type*} [AddCommGroup G] [TopologicalSpace G]
  {Γ : AddSubgroup G}
  [AddCommGroup I]

/-- An additively indexed family of distinct characters trivial on Γ and separating cosets. -/
structure IsFamily (Γ : AddSubgroup G) (e : I → AddCharacter G) : Prop where
  add (i j) : e (i + j) = e i * e j
  inj : Function.Injective e
  ann (x : G) : (∀ i, e i x = 1) ↔ x ∈ Γ

private def periodic (Γ : AddSubgroup G) (p : G → ℂ) : Prop :=
  ∀ (a : Γ) x, p (a + x) = p x

private theorem desc {p : G → ℂ} (hc : Continuous p) (hp : periodic Γ p) :
    ∃ P : C(G ⧸ Γ, ℂ), ∀ x : G, P x = p x := by
  have h (x y : G) (e : (x : G ⧸ Γ) = y) : p x = p y := by
    simpa using hp ⟨_, QuotientAddGroup.eq_iff_sub_mem.mp e⟩ y
  let f : G ⧸ Γ → ℂ := Quotient.lift p (fun x y r => h x y (Quotient.sound r))
  refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
  exact (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr hc

namespace IsFamily

variable {e : I → AddCharacter G} (he : IsFamily Γ e)
include he

private theorem zero : e 0 = 1 := by simpa using he.add 0 0

private theorem neg (i : I) : e (-i) = (e i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← he.add, neg_add_cancel, he.zero])

private theorem add_lattice (i : I) (a : Γ) (x : G) :
    e i (a + x) = e i x := by rw [AddCharacter.map_add, (he.ann a).mpr a.property, one_mul]

private theorem dense [CompactSpace (G ⧸ Γ)] (S : Submodule ℂ C(G ⧸ Γ, ℂ))
    (h : ∀ i (P : C(G ⧸ Γ, ℂ)), (∀ x : G, P x = (e i x : ℂ)) → P ∈ S) : Dense (S : Set C(G ⧸ Γ, ℂ)) := by
  let M : Submonoid C(G ⧸ Γ, ℂ) :=
    { carrier := {P | ∃ i, ∀ x : G, P x = (e i x : ℂ)}
      one_mem' := ⟨0, by simp [he.zero]⟩
      mul_mem' := by
        rintro P Q ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨i+j, by simp [hi, hj, he.add]⟩ }
  have st : star (M : Set C(G ⧸ Γ, ℂ)) ⊆ (M : Set C(G ⧸ Γ, ℂ)) := by
    intro P hp
    obtain ⟨i, hi⟩ : star P ∈ M := hp
    refine ⟨-i, fun x => ?_⟩
    rw [he.neg, AddCharacter.inv_apply, Circle.coe_inv_eq_conj, ← hi]
    simp
  let A := StarAlgebra.adjoin ℂ (M : Set C(G ⧸ Γ, ℂ))
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := (QuotientAddGroup.isQuotientMap_mk Γ).surjective x
    obtain ⟨y, rfl⟩ := (QuotientAddGroup.isQuotientMap_mk Γ).surjective y
    obtain ⟨i, hi⟩ := not_forall.mp ((he.ann (x-y)).not.mpr
      (QuotientAddGroup.eq_iff_sub_mem.not.mp hxy))
    obtain ⟨P, hp⟩ := desc (Γ := Γ) (p := fun z => (e i z : ℂ))
      (by fun_prop) (fun a z => by simp only [he.add_lattice])
    have hp' : P ∈ M := ⟨i, hp⟩
    refine ⟨_, ⟨P, StarAlgebra.subset_adjoin ℂ _ hp', rfl⟩, fun heq => hi ?_⟩
    rw [AddCharacter.map_sub, div_eq_one]
    exact Subtype.ext ((hp x).symm.trans (heq.trans (hp y)))
  have sub : A.toSubalgebra.toSubmodule ≤ S := by
    rw [StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right st,
      Submonoid.closure_eq, Submodule.span_le]
    rintro P ⟨i, hi⟩
    exact h i P hi
  intro P
  apply closure_mono (show (A : Set C(G ⧸ Γ, ℂ)) ⊆ S from sub)
  change P ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
  trivial

end IsFamily

variable [T2Space G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure]
  {D : Set G} (hd : IsAddFundamentalDomain Γ D μ)
  (hD : IsCompact (closure D))

omit [IsTopologicalAddGroup G] [μ.IsAddHaarMeasure] in
private theorem int [hμ : IsAddHaarMeasureForMapOrZero μ] {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : G → E} (hc : Continuous f) (hD : IsCompact (closure D)) :
    Integrable f (μ.restrict D) := by
  let := hμ.haar
  exact (hc.continuousOn.integrableOn_compact hD).mono_set subset_closure

namespace IsFamily

variable [Countable Γ] {e : I → AddCharacter G} (he : IsFamily Γ e)

include hd he hD in
private theorem vanish [CompactSpace (G ⧸ Γ)] {p : G → ℂ}
    (hc : Continuous p) (hp : periodic Γ p)
    (hz : ∀ i, ∫ x in D, p x * (e i x : ℂ) ∂μ = 0) :
    p = 0 := by
  have hi (P : C(G ⧸ Γ, ℂ)) : Integrable (fun x => p x * P x) (μ.restrict D) :=
    int (hc.mul (P.continuous.comp QuotientAddGroup.continuous_mk)) hD
  let L : C(G ⧸ Γ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P => ∫ x in D, p x * P x ∂μ
      map_add' := fun P Q => by
        simp only [ContinuousMap.add_apply, mul_add]; exact integral_add (hi P) (hi Q)
      map_smul' := fun c P => by simp [mul_left_comm _ c, integral_const_mul] }
  have hL : Continuous L := by
    refine (L.mkContinuous (∫ x in D, ‖p x‖ ∂μ) (fun P => ?_)).continuous
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((int hc hD).norm.mul_const _) (Eventually.of_forall
      fun x => by rw [norm_mul]; gcongr; exact P.norm_coe_le_norm _)
  obtain ⟨P, hP⟩ := desc hc hp
  have hdns := he.dense (LinearMap.ker L) (by
    intro i Q hQ
    change ∫ x in D, p x * Q x ∂μ = 0
    simp_rw [hQ]; exact hz i)
  have hp2 : ∫ x in D, Complex.normSq (p x) ∂μ = 0 := by
    have : ∫ x in D, p x * (star P) x ∂μ = 0 :=
      closure_minimal (t := {Q | L Q = 0}) (fun _ h => h)
        (isClosed_eq hL continuous_const) (hdns (star P))
    simp only [ContinuousMap.star_apply, hP] at this
    simp only [← starRingEnd_apply, Complex.mul_conj,
      integral_complex_ofReal] at this
    exact_mod_cast this
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => Complex.normSq_nonneg _)
    (int (by fun_prop) hD)).mp hp2
  refine Measure.eq_of_ae_eq (μ := μ) ?_ hc continuous_zero
  refine hd.measure_zero_of_invariant {x | p x ≠ 0} (fun a => ?_) ?_
  · ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    exact (iff_of_eq (by change (p ((-a : Γ) + x) ≠ _) = (p x ≠ _); rw [hp (-a)]))
  · rw [← Measure.restrict_apply (show MeasurableSet {x | p x ≠ 0} from
      hc.measurable (measurableSet_singleton _).compl)]
    change p =ᵐ[μ.restrict D] 0
    exact hae.mono fun _ h => Complex.normSq_eq_zero.mp h

omit [T2Space G] in
include hd he in
private theorem orth {i : I} (hi : i ≠ 0) :
    ∫ x in D, (e i x : ℂ) ∂μ = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp
    (show e i ≠ 1 by rw [← he.zero]; exact he.inj.ne hi)
  have h : ∫ x in D, (e i x : ℂ) ∂μ = ∫ x in D, (e i (y + x) : ℂ) ∂μ := by
    refine (hd.setIntegral_eq (hd.vadd_of_comm y) (fun a x => ?_)).trans ?_
    · exact congrArg (fun z : Circle => (z : ℂ)) (he.add_lattice i a x)
    · exact (measurePreserving_add_left μ y).setIntegral_image_emb
        (Homeomorph.addLeft y).measurableEmbedding _ _
  simp only [AddCharacter.map_add, Circle.coe_mul, integral_const_mul] at h
  by_contra hn
  exact hy (Subtype.ext (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)))

include hd he hD in
private theorem coeff [Countable I] {c : I → ℂ} (hs : Summable c) (i : I) :
    ∫ x in D, (∑' j, c j * (e (-j) x : ℂ)) * (e i x : ℂ) ∂μ = c i * μ.real D := by
  have h : HasSum (fun j => ∫ x in D, c j * (e (-j + i) x : ℂ) ∂μ)
      (∫ x in D, (∑' j, c j * (e (-j) x : ℂ)) * (e i x : ℂ) ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun j _ => ‖c j‖)
    · intro j
      apply Continuous.aestronglyMeasurable
      fun_prop
    · exact fun j => Eventually.of_forall (by simp)
    · exact Eventually.of_forall fun _ => hs.norm
    · exact int continuous_const hD
    · refine Eventually.of_forall fun x => ?_
      simp only [he.add, AddCharacter.mul_apply, Circle.coe_mul, ← mul_assoc]
      have hs' : Summable (fun j => c j * (e (-j) x : ℂ)) :=
        hs.norm.of_norm_bounded (by simp)
      exact hs'.hasSum.mul_right _
  rw [← h.tsum_eq, tsum_eq_single i]
  · simp [he.zero, Complex.real_smul, mul_comm]
  · intro j hj
    rw [integral_const_mul, he.orth hd (mt neg_add_eq_zero.mp hj), mul_zero]

include hd he hD in
private theorem at_zero [Countable I] [CompactSpace (G ⧸ Γ)] {p : G → ℂ}
    (hc : Continuous p) (hp : periodic Γ p) {c : I → ℂ} (hs : Summable c)
    (heq : ∀ i, ∫ x in D, p x * (e i x : ℂ) ∂μ = c i) :
    μ.real D * p 0 = ∑' i, c i := by
  let a (x : G) := μ.real D * p x
  let b (x : G) := ∑' j, c j * (e (-j) x : ℂ)
  have ca : Continuous a := continuous_const.mul hc
  have cb : Continuous b :=
    continuous_tsum (fun _ => by fun_prop) hs.norm (by simp)
  have : a = b := by
    apply sub_eq_zero.mp
    refine he.vanish hd hD (ca.sub cb) (fun g x => ?_) (fun i => ?_)
    · simp [a, b, hp g, he.add_lattice]
    · simp only [Pi.sub_apply, sub_mul]
      have ce : Continuous (fun x => (e i x : ℂ)) := by fun_prop
      rw [integral_sub (int (f := fun x => a x * (e i x : ℂ)) (ca.mul ce) hD)
        (int (f := fun x => b x * (e i x : ℂ)) (cb.mul ce) hD)]
      simp only [a, b, he.coeff hd hD hs]
      simp only [mul_assoc, integral_const_mul, heq]
      rw [mul_comm, sub_self]
  simpa [a, b] using congrFun this 0

omit [T2Space G] in
include hd in
private theorem unfold_integral {g : G → ℂ} (hc : Continuous g) (hi : Integrable g μ) :
    ∫ x in D, (∑' a : Γ, g (a + x)) ∂μ = ∫ y, g y ∂μ := by
  rw [hd.integral_eq_tsum'' g hi, integral_tsum]
  · rfl
  · intro a
    exact (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact (hd.lintegral_eq_tsum'' _).symm.trans_ne hi.2.ne

include hd he hD in
theorem poisson [Countable I] [CompactSpace (G ⧸ Γ)] {f : G → ℂ}
    (hc : Continuous f) (hi : Integrable f μ)
    (cp : Continuous (fun x => ∑' a : Γ, f (a + x)))
    {c : I → ℂ} (hs : Summable c)
    (hf : ∀ i, ∫ x, (e i x : ℂ) * f x ∂μ = c i) :
    μ.real D * (∑' a : Γ, f a) = ∑' i, c i := by
  suffices μ.real D * (∑' a : Γ, f (a + 0)) = ∑' i, c i by simpa
  refine he.at_zero hd hD cp (fun b x => ?_) hs (fun i => ?_)
  · simp only [← add_assoc]
    exact (Equiv.addRight b).tsum_eq (fun a : Γ => f (a + x))
  · have ce : Continuous (fun x => (e i x : ℂ)) := by fun_prop
    rw [← hf, ← unfold_integral hd (g := fun x => (e i x : ℂ) * f x) (ce.mul hc)
      (hi.bdd_mul (c := 1) ce.aestronglyMeasurable (by simp))]
    simp only [he.add_lattice, tsum_mul_left]
    simp only [mul_comm]

end IsFamily
end Poisson
end OAI.NumberTheory.Langlands
