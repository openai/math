module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.BRings
public import Mathlib.FieldTheory.LinearDisjoint
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
import Mathlib.RingTheory.Trace.Basic

/-!
# Algebraic constants for period subrings

Linear disjointness. Power test on `enlarge` using Galois conjugation on
the second factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

section Fields

open IntermediateField

variable {F L K : Type*} [Field F] [Field L] [Field K] [Algebra F K]
  [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- If A has no new constants, in characteristic zero, base change to
an algebraic extension preserves linear independence in A. -/
lemma linearDisjoint_regular [CharZero L] [Algebra.IsAlgebraic F K]
    (A : IntermediateField F L)
    (hA : ∀ a : A, IsIntegral F a → ∃ k, algebraMap F A k = a) :
    A.LinearDisjoint K := by
  let b := Module.Free.chooseBasis F A
  refine LinearDisjoint.of_basis_left b
    (linearIndependent_iff_finset_linearIndependent.mpr fun s =>
     Fintype.linearIndependent_iff.mpr fun z hz i => ?_)
  by_contra hi
  let v : s → A := b ∘ Subtype.val
  change ∑ j, z j • (algebraMap A L (v j)) = 0 at hz
  let c (j : s) := algebraMap K L (z j / z i)
  have hc (j) : IsIntegral F (c j) :=
    isIntegral_algebraMap_iff.mpr (Algebra.IsIntegral.isIntegral _)
  let E := IntermediateField.adjoin A (Set.range c)
  have : FiniteDimensional A E :=
    finiteDimensional_adjoin (by rintro _ ⟨j,rfl⟩; exact (hc j).tower_top)
  let x (j : s) : E := ⟨c j, subset_adjoin _ _ ⟨j,rfl⟩⟩
  have : IsScalarTower F E L := .of_algebraMap_eq fun _ => rfl
  have hx (j) : IsIntegral F (x j) :=
    isIntegral_algebraMap_iff.mp (hc j)
  choose t ht using fun j => hA (Algebra.trace A E (x j)) (Algebra.isIntegral_trace (hx j))
  have eq : ∑ j, v j • x j = 0 := by
    apply (algebraMap E L).injective
    rw [map_sum, map_zero]
    calc
      _ = (∑ j, z j • algebraMap A L (v j)) / algebraMap K L (z i) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
          show algebraMap E L (x j) = algebraMap K L (z j / z i) from rfl,
          map_div₀, Algebra.smul_def]
        ring
      _ = 0 := by rw [hz, zero_div]
  have hzero : t i = 0 := by
    refine Fintype.linearIndependent_iff.mp (show LinearIndependent F v from
      b.linearIndependent.comp _ Subtype.val_injective) t ?_ i
    replace eq := congrArg (Algebra.trace A E) eq
    rw [map_zero, map_sum] at eq
    rw [← eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← ht, smul_eq_mul, Algebra.smul_def, mul_comm]
  have hxi : x i = algebraMap A E 1 :=
    Subtype.ext (by simp [x, c, hi])
  have := ht i
  rw [hzero, map_zero, hxi, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at this
  have : Module.finrank A E = 0 := by exact_mod_cast this.symm
  exact Module.finrank_pos.ne' this

end Fields

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

/-- Regularity properties used in constants extension. -/
structure ConstRegular (B : Subalgebra ℚ_[p] (BD p)) : Prop where
  unram_mem (x : unram p) : algebraMap (unram p) _ x ∈ B
  noRam : NoRam B

namespace ConstRegular

lemma cris (h : BCFixed) : ConstRegular (BC p) :=
  ⟨BC.unram_mem, .cris h⟩

lemma st (h : BCFixed) : ConstRegular (BS p) :=
  ⟨fun x => BC_le_BS (BC.unram_mem x), .st h⟩

variable {B : Subalgebra ℚ_[p] (BD p)} (h : ConstRegular B)

local notation "U" => unram p
local notation "K" => Qpbar p

def asUnram : Subalgebra U (BD p) :=
  { B.toSubsemiring with algebraMap_mem' := h.unram_mem }

def fracUnram : IntermediateField U (BD p) :=
  { (fracB B).toSubfield with
    algebraMap_mem' := fun x => mem_fracB (h.unram_mem x) }

lemma frac_LD : h.fracUnram.LinearDisjoint K := by
  apply linearDisjoint_regular
  intro a ha
  have ha' := ha.map h.fracUnram.val
  have acl : IsAIC K := (IsAIC.iff_isAlgClosed K).mpr inferInstance
  obtain ⟨c,hc⟩ := acl.range_integral (IsIntegral.tower_top ha')
  have hm : c ∈ U := h.noRam c (by rw [hc]; exact a.property)
  exact ⟨⟨c,hm⟩, Subtype.ext hc⟩

abbrev Kmap (p : ℕ) [Fact p.Prime] :=
  IsScalarTower.toAlgHom (unram p) (Qpbar p) (BD p)

lemma li_right {ι : Type*} {c : ι → K} (hc : LinearIndependent U c) :
    LinearIndependent h.fracUnram (algebraMap K (BD p) ∘ c) :=
  IntermediateField.LinearDisjoint.linearIndependent_right' h.frac_LD hc

/-- Expand in constant coefficients, on a family independent even over K. -/
lemma expansion {x : BD p} (hx : x ∈ enlarge B) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → BD p) (c : ι → K),
      (∀ i, b i ∈ B) ∧ LinearIndependent K b ∧ ∑ i, c i • b i = x := by
  have hs : x ∈ Submodule.span K (B : Set (BD p)) := by
    rw [← B.adjoin_eq_span_of_eq_span K (S := (B : Set _)) (Submodule.span_eq _).symm]
    suffices he : enlarge B ≤
        (Algebra.adjoin K (B : Set (BD p))).restrictScalars ℚ_[p] from he hx
    apply enlarge_le
    · intro x hx; exact Algebra.subset_adjoin (R := K) (s := (B : Set (BD p))) hx
    · exact fun _ => (Algebra.adjoin K (B : Set (BD p))).algebraMap_mem _
  obtain ⟨t,ht,he,hli⟩ := exists_linearIndependent K (B : Set (BD p))
  rw [← he] at hs
  obtain ⟨c,u,hu,-,hc⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hs
  refine ⟨u, inferInstance, Subtype.val, c ∘ Subtype.val,
    fun i => ht (hu i.property), ?_, ?_⟩
  · exact hli.comp (Set.inclusion hu) (Set.inclusion_injective hu)
  · exact (Finset.sum_attach u (fun i => c i • i)).trans hc

open scoped TensorProduct

lemma pow_conj_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {A C : Subalgebra R S} (d : A.LinearDisjoint C) (g : C →ₐ[R] S)
    {ι : Type*} [Fintype ι] (a : ι → A) (c : ι → C) (q : ℕ) (z : A)
    (hz : (∑ i, (a i:S) * c i)^q = z) :
    (∑ i, (a i:S) * g (c i))^q = z := by
  have eq : (∑ i, a i ⊗ₜ[R] c i)^q = z ⊗ₜ[R] (1:C) := by
    apply (Subalgebra.linearDisjoint_iff_injective.mp d)
    simpa using hz
  let L : (A ⊗[R] C) →ₐ[R] S := Algebra.TensorProduct.lift A.val g (fun _ _ => mul_comm _ _)
  have hL (x : A) (y : C) : L (x ⊗ₜ[R] y) = (x : S) * g y :=
    Algebra.TensorProduct.lift_tmul A.val g _ x y
  have he := congrArg L eq
  simp only [map_pow, map_sum, hL, map_one, mul_one] at he
  exact he

include h in
lemma pow_conj (g : K ≃ₐ[U] K) {ι : Type*} [Fintype ι] {b : ι → BD p} (hb : ∀ i, b i ∈ B)
    (c : ι → K) {q : ℕ} (hq : (∑ i, c i • b i)^q ∈ fracB B) :
    (∑ i, g (c i) • b i)^q = (∑ i, c i • b i)^q := by
  let F := h.fracUnram.toSubalgebra
  let S := (Kmap p).range
  let e : K ≃ₐ[U] S := AlgEquiv.ofInjectiveField _
  let b' (i : ι) : F := ⟨_, mem_fracB (hb i)⟩
  let z : F := ⟨_, hq⟩
  let g' := (Kmap p).comp (e.symm.trans g).toAlgHom
  have hz : (∑ i, (b' i : BD p) * e (c i)) ^ q = z := by
    change _ = (∑ i, c i • b i)^q
    refine congrArg (· ^ q) (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Algebra.smul_def, mul_comm]
    rfl
  have d : F.LinearDisjoint S := h.frac_LD
  refine Eq.trans ?_ (pow_conj_aux d g' b' (fun i => e (c i)) q z hz)
  refine congrArg (· ^ q) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [Algebra.smul_def, mul_comm]
  change b i * _ = b i * algebraMap K _ (g (e.symm (e (c i))))
  rw [e.symm_apply_apply]

lemma unram_of_fix (x : K) (hx : ∀ g : K ≃ₐ[U] K, g x = x) : x ∈ U := by
  obtain ⟨a,rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed x).mpr hx
  exact a.property

include h

lemma mem_alg (x : K) (hx : x ∈ U) : algebraMap K _ x ∈ B :=
  h.unram_mem ⟨x,hx⟩

/-- Power relation over frac(B) forces pure scalar extension. -/
lemma of_pow {x} (hx : x ∈ enlarge B) {q : ℕ} (hq : 0 < q)
    (hf : x^q ∈ fracB B) :
    ∃ (a : K) (b : BD p), a^q ∈ U ∧ b ∈ B ∧ x = algebraMap K _ a * b := by
  by_cases h0 : x = 0
  · exact ⟨1, 0, pow_mem (one_mem _) _, zero_mem _, by rw [mul_zero,h0]⟩
  obtain ⟨ι, _, b, c, hb, hli, hx⟩ := expansion hx
  have conj (g : K ≃ₐ[U] K) : ∃ ζ : K, ζ^q = 1 ∧ ∀ i, g (c i) = ζ * c i := by
    let y := ∑ i, g (c i) • b i
    have hy : y^q = x^q := (h.pow_conj g hb c (by rwa [hx])).trans (by rw [hx])
    have hz : (y/x)^q = 1 := by rw [div_pow, hy, div_self (pow_ne_zero _ h0)]
    have acl : IsAIC K := (IsAIC.iff_isAlgClosed K).mpr inferInstance
    obtain ⟨ζ,hζ⟩ := acl.range_integral (IsIntegral.of_pow hq (hz.symm ▸ isIntegral_one))

    refine ⟨ζ, (algebraMap K (BD p)).injective (by rw [map_pow, hζ, hz, map_one]), fun i => ?_⟩
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli
      (fun j => g (c j) - ζ*c j) ?_ i)
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hx]
    change y - ζ • x = 0
    rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ h0, sub_self]
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hall
    apply h0
    simp [← hx,hall]
  refine ⟨c i, ∑ j, (c j / c i) • b j, unram_of_fix _ (fun g => ?_), sum_mem (fun j _ => ?_), ?_⟩
  · obtain ⟨ζ,hζ,hg⟩ := conj g
    rw [map_pow, hg, mul_pow, hζ, one_mul]
  · rw [Algebra.smul_def]
    refine mul_mem (h.mem_alg _ (unram_of_fix _ (fun g => ?_))) (hb _)
    obtain ⟨ζ,hζ,hg⟩ := conj g
    have : ζ ≠ 0 := by rintro rfl; rw [zero_pow hq.ne'] at hζ; exact zero_ne_one hζ
    rw [map_div₀, hg, hg, mul_div_mul_left _ _ this]
  · rw [← hx, ← Algebra.smul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_smul, mul_div_cancel₀ _ hi]

lemma of_frac {x} (hx : x ∈ enlarge B) (hf : x ∈ fracB B) : x ∈ B := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.of_pow hx (q := 1) (by decide) (by rwa [pow_one])
  rw [pow_one] at ha
  exact mul_mem (h.mem_alg a ha) hb

lemma of_mul {x} (hx : x ∈ enlarge B) {y} (hy : y ∈ B) (hne : y ≠ 0)
    (hm : x*y ∈ B) : x ∈ B := by
  apply h.of_frac hx
  rw [← mul_div_cancel_right₀ x hne]
  exact (fracB B).div_mem (mem_fracB hm) (mem_fracB hy)

end ConstRegular

end OAI.NumberTheory.Transcendence.Deep
