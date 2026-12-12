module

public import OAI.NumberTheory.ABC.Witt.Vec
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import OAI.NumberTheory.ABC.Witt.Specialization
import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.FieldTheory.Galois.GaloisClosure

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter MvPolynomial NumberField OAI.NumberTheory.ABC.Witt

namespace Descent

variable {ι α : Type}

/-! ### Linear algebra -/

section
open OAI.NumberTheory.Vojta.Geometry Ultrafield

private lemma projection {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime] {ν : Type}
    {S : Finset ν} {c : (i : ι) → ν → ZMod (p i)}
    (hp : Tendsto p u atTop)
    (hc : ∀ i, ∃ m ∈ S, c i m ≠ 0) :
    ∃ a : ν → ℚ, (∃ m ∈ S, a m ≠ 0) ∧
      ∀ t : ν → ℤ, ∑ m ∈ S, t m • a m ≠ 0 →
        ∀ᶠ i in u, ∑ m ∈ S, t m • c i m ≠ 0 := by
  let R := Ultrafield u (fun i => ZMod (p i))
  let : CharZero R := charZero_of_inj_zero fun n hn => by
    have he : ∀ᶠ i in u, (n : ZMod (p i)) = 0 :=
      (mk_eq_zero (x := (n : ∀ i, ZMod (p i)))).mp (by rwa [map_natCast])
    obtain ⟨i, hi, hlt⟩ := (he.and (hp.eventually (eventually_gt_atTop n))).exists
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).mp hi) hlt
  obtain ⟨m, hm, he⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet
    (P := fun m i => c i m ≠ 0) (f := u)).mp (Eventually.of_forall hc)
  let C (m : ν) : ∀ i, ZMod (p i) := fun i => c i m
  have hC : (mk (C m) : R) ≠ 0 := mk_ne_zero.mpr he
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hC
  refine ⟨fun m => f (mk (C m)), ⟨m, hm, hf⟩, fun t ht => ?_⟩
  have hsum : f (mk (∑ m ∈ S, t m • C m)) ≠ 0 := by
    simpa only [map_sum, map_zsmul] using ht
  filter_upwards [(mk_ne_zero (x := ∑ m ∈ S, t m • C m) (u := u)).mp
    (fun e => hsum (e ▸ map_zero f))] with i hi
  simpa only [Finset.sum_apply, Pi.smul_apply] using hi

end

/-! ### Trace detection -/

section

variable {ν K : Type} [Field K] [NumberField K]

private lemma trace_detect {x : K} (hx : x ≠ 0) :
    ∃ b : 𝓞 K, Algebra.trace ℚ K (x * b.val) ≠ 0 := by
  have ha : IsAlgebraic ℤ x⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn, hi⟩ := ha.exists_integral_multiple
  refine ⟨⟨_, hi⟩, ?_⟩
  change Algebra.trace ℚ K (x * (n • x⁻¹)) ≠ 0
  rw [mul_smul_comm, mul_inv_cancel₀ hx, zsmul_eq_mul, mul_one,
    ← map_intCast (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by exact_mod_cast hn)

private lemma trace_dot {S : Finset ν} {a : ν → ℚ} {y : ν → 𝓞 K}
    (hy : ∑ m ∈ S, a m • (y m).val ≠ 0) :
    ∃ b : 𝓞 K, ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • a m ≠ 0 := by
  obtain ⟨b, hb⟩ := trace_detect hy
  rw [Finset.sum_mul, map_sum] at hb
  refine ⟨b, ?_⟩
  simp_rw [zsmul_eq_mul, Algebra.coe_trace_int]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  rfl

variable [IsGalois ℚ K]

private lemma trace_sum (x : 𝓞 K) :
    (Algebra.trace ℤ _ x : 𝓞 K) = ∑ σ : Gal(K/ℚ), RingOfIntegers.mapRingHom σ.toRingHom x := by
  have h := trace_eq_sum_automorphisms (K := ℚ) (x := x.val)
  rw [← Algebra.coe_trace_int, map_intCast] at h
  apply RingOfIntegers.ext
  simp only [map_intCast, map_sum]
  exact h

private lemma reduce_dot {R : Type} [CommRing R] (red : 𝓞 K →+* R)
    {S : Finset ν} {y : ν → 𝓞 K} {b : 𝓞 K} {c : ν → R}
    (h : ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • c m ≠ 0) :
    ∃ σ : Gal(K/ℚ), ∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m)) ≠ 0 := by
  contrapose! h
  simp_rw [zsmul_eq_mul, ← map_intCast red, trace_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp_rw [map_mul]
  rw [show (0 : R) = (∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m))) *
      red (RingOfIntegers.mapRingHom σ.toRingHom b) by rw [h, zero_mul], Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, mul_assoc]

end

/-! ### The exceptional polynomial -/

section

variable [Finite α]

private lemma equation {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (hp : Tendsto p u atTop)
    {P : (i : ι) → MvPolynomial α (ZMod (p i))} {d : ℕ}
    (hne : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).IsHomogeneous d) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : α → 𝓞 K),
      aeval (fun j => (x j).val) Q ≠ 0 →
        ∀ᶠ i in u, ∀ red : 𝓞 K →+* ZMod (p i),
          ∃ σ : Gal(K/ℚ), eval (red ∘ RingOfIntegers.mapRingHom σ.toRingHom ∘ x) (P i) ≠ 0 := by
  classical
  let S : Finset (α →₀ ℕ) := (Finsupp.finite_of_degree_eq d).toFinset
  have hS (m) : m ∈ S ↔ m.degree = d := Set.Finite.mem_toFinset _
  have hs (i) : (P i).support ⊆ S := by
    intro m hm
    rw [hS, Finsupp.degree_eq_weight_one]
    exact hd i (mem_support_iff.mp hm)
  have hc (i) : ∃ m ∈ S, (P i).coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr (hne i)
    exact ⟨m, hs i hm, mem_support_iff.mp hm⟩
  obtain ⟨a, ⟨m, hm, ha⟩, proj⟩ := projection (c := fun i m => (P i).coeff m) hp hc
  refine ⟨∑ m ∈ S, monomial m (a m), ?_, ?_, ?_⟩
  · intro h
    exact ha (by
      simpa [hm] using congrArg (fun x : MvPolynomial α ℚ => x.coeff m) h)
  · exact IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ((hS e).mp he)
  intro K _ _ _ x hx
  let y (e : α →₀ ℕ) := ∏ j ∈ e.support, x j ^ e j
  have hy : ∑ e ∈ S, a e • (y e).val ≠ 0 := by
    simpa only [map_sum, aeval_monomial, Finsupp.prod, y, RingOfIntegers.coe_eq_algebraMap,
      map_prod, map_pow, Algebra.smul_def] using hx
  obtain ⟨b, hb⟩ := trace_dot hy
  filter_upwards [proj _ hb] with i hi red
  obtain ⟨σ, hσ⟩ := reduce_dot red hi
  refine ⟨σ, ?_⟩
  rw [eval_eq, Finset.sum_subset (hs i)]
  · simpa only [Function.comp_apply, y, map_prod, map_pow] using hσ
  · intro e _ he
    rw [notMem_support_iff.mp he, zero_mul]

end

/-! ### Common field and supply of reductions -/

section
open OAI.NumberTheory.Transcendence (qbar)

private abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

local instance (K : Stage) : NumberField K := NumberField.of_module_finite ℚ K

-- Constructor as in Mathlib FieldTheory/Galois/GaloisClosure.lean (`adjoin`),
-- specialized/adapted to the situation here. Their file notice:
-- Copyright (c) 2024 Nailin Guan. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Nailin Guan, Yuyang Zhao
private lemma eventually_embed (L : Type) [Field L] [NumberField L] :
    ∀ᶠ K : Stage in atTop, Nonempty (L →ₐ[ℚ] K) := by
  let K₀ : Stage :=
    { toIntermediateField := IntermediateField.normalClosure ℚ L qbar
      finiteDimensional := normalClosure.is_finiteDimensional _ _ _
      isGalois := IsGalois.normalClosure _ _ _ }
  let f : L →ₐ[ℚ] K₀ :=
    (normalClosure.algHomEquiv ℚ L qbar).symm IsAlgClosed.lift
  exact (eventually_ge_atTop K₀).mono fun K h =>
    ⟨(IntermediateField.inclusion
      (show K₀.toIntermediateField ≤ K.toIntermediateField from h)).comp f⟩

private lemma common [Finite ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ i, Nonempty (L i →ₐ[ℚ] K) := by
  obtain ⟨K, h⟩ := (eventually_all.mpr (fun i => eventually_embed (L i))).exists
  exact ⟨K, inferInstance, inferInstance, K.isGalois, h⟩

/-- A family of primes eventually allowing reductions for each fixed field,
constructed by indexing by an exhausting system of Galois fields. -/
private lemma supply (s p₀ : ℕ) :
    ∃ (ι : Type) (u : Ultrafilter ι) (p : ι → ℕ) (_ : ∀ i, Fact (p i).Prime),
      Tendsto p u atTop ∧ (∀ i, p₀ ≤ p i) ∧
      ∀ (K : Type) [Field K] [NumberField K],
        ∀ᶠ i in u, Nonempty (𝓞 K →+* W (p i) s (ZMod (p i))) := by
  let u := Ultrafilter.of (atTop : Filter (Stage × ℕ))
  have hu : (u : Filter (Stage × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have h (i : Stage × ℕ) : ∃ p : ℕ, ∃ _ : Fact p.Prime,
      max p₀ i.2 ≤ p ∧ Nonempty (𝓞 i.1 →+* W p s (ZMod p)) := by
    obtain ⟨p, ⟨hp, h⟩, hle⟩ :=
      ((OAI.NumberTheory.ABC.Witt.frequently_witt (𝓞 i.1) s).and_eventually
        (eventually_ge_atTop (max p₀ i.2))).exists
    exact ⟨p, hp, hle, h⟩
  choose p hp hle hred using h
  refine ⟨_, u, p, hp, tendsto_atTop.mpr fun b => ?_,
    fun i => (le_max_left ..).trans (hle i), ?_⟩
  · exact ((eventually_ge_atTop ((⊥ : Stage), b)).filter_mono hu).mono
      fun i hi => hi.2.trans ((le_max_right ..).trans (hle i))
  intro K _ _
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_embed K)
  filter_upwards [(eventually_ge_atTop (K₀, 0)).filter_mono hu] with i hi
  obtain ⟨f⟩ := hK₀ i.1 hi.1
  obtain ⟨red⟩ := hred i
  exact ⟨red.comp (RingOfIntegers.mapRingHom f.toRingHom)⟩

end

/-! ### Simultaneous avoidance -/

variable (good : (p : ℕ) → [Fact p.Prime] → MvPolynomial α (ZMod p) → Prop)

/-- Off a single rational exception we can ensure avoidance of good
mod-`p` equations for a list, simultaneously, by choosing embeddings
for the fields in the list into a common number field. -/
@[expose] public def Works (s : ℕ) [NeZero s] (Q : MvPolynomial α ℚ) : Prop :=
  ∀ (J : Type) [Finite J] (L : J → Type) [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    (x : (j : J) → α → 𝓞 (L j)),
    (∀ j, aeval (fun a => (x j a).val) Q ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : (j : J) → L j →+* K),
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
        ∃ P, good p P ∧
          ∀ j, eval (W.base ∘ red ∘ RingOfIntegers.mapRingHom (f j) ∘ x j) P ≠ 0

/-- Having some good equation of fixed degree over each sufficiently large prime
suffices to find a rational equation with this property, of the same degree. -/
public theorem descend [Finite α] (d s : ℕ) [NeZero s]
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
       ∃ P : MvPolynomial α (ZMod p), P ≠ 0 ∧ P.IsHomogeneous d ∧ good p P) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧ Works good s Q := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp h
  obtain ⟨I, u, p, hp, ht, hle, hred⟩ := supply s p₀
  choose P hne hd hg using fun i => @hp₀ _ (hle i) (hp i)
  obtain ⟨Q, hQ, hQd, hspec⟩ := equation ht hne hd
  refine ⟨Q, hQ, hQd, ?_⟩
  intro J _ L _ _ x hx
  obtain ⟨K, _, _, _, hem⟩ := common L
  let f (j : J) := (hem j).some
  let y (j : J) := RingOfIntegers.mapRingHom (f j).toRingHom ∘ x j
  have hy (j : J) : aeval (fun a => (y j a).val) Q ≠ 0 := by
    change aeval (fun a => f j (x j a).val) Q ≠ 0
    rw [← comp_aeval_apply]
    exact (map_ne_zero (f j)).mpr (hx j)
  have main : ∃ᶠ n : ℕ in atTop, ∃ σ : J → Gal(K/ℚ),
      ∃ (_ : Fact n.Prime) (red : 𝓞 K →+* W n s (ZMod n)), ∃ P,
        good n P ∧ ∀ j, eval
          (W.base ∘ red ∘ RingOfIntegers.mapRingHom (σ j).toRingHom ∘ y j) P ≠ 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hred K, eventually_all.mpr fun j => hspec K (y j) (hy j)] with i hr hi
    obtain ⟨red⟩ := hr
    choose σ hσ using fun j => hi j (W.base.comp red)
    exact ⟨σ, hp i, red, P i, hg i, hσ⟩
  obtain ⟨σ, hσ⟩ := frequently_exists.mp main
  exact ⟨K, inferInstance, inferInstance,
    fun j => (σ j).toRingHom.comp (f j).toRingHom, hσ⟩

end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
