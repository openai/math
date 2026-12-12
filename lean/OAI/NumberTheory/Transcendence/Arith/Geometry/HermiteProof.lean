module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite
public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import Mathlib.RingTheory.DedekindDomain.Different
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Explicit Hermite bound

For the crude discriminant bound we bound denominators in the codifferent
by approximating the trace. Suppose `p^k` exceeds the degree. An element
of the codifferent cannot be as large as `p^k` at any place over `p`: else
we can choose an element of the codifferent by approximation so its trace
is close to (local degree)/`p^k`. In the unramified case and for `p` larger
than the degree, this gives integrality; thus multiplying by a uniform
power of a factorial gives integrality everywhere, bounding the norm of
the different.

We use Mathlib's Hermite proof (NumberField.Discriminant.Basic) in the
bounded-discriminant case: Minkowski produces a primitive integer with
all conjugates bounded, hence minimal polynomial bounded. We adapt its
argument to keep explicit natural number bounds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

namespace Hermite

open NumberField Local Polynomial Filter
open scoped IntermediateField

/-! ## Crude different bound -/

variable {K : Type} [Field K] [NumberField K]

private abbrev dual (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1

private lemma dual_trace_le {x : K} (hx : x ∈ dual K) (p : ℕ) [Fact p.Prime] :
    ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ x‖ ≤ 1 := by
  have h := (FractionalIdeal.mem_dual (by exact one_ne_zero)).mp hx 1 (by simp)
  rw [Algebra.traceForm_apply, mul_one] at h
  obtain ⟨z, hz⟩ := h
  rw [← trace_eq_sum_embeddings, ← hz, ← IsScalarTower.algebraMap_apply,
    eq_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _

/-- A place-by-place bound for the codifferent. -/
public lemma dual_small {w : K} (hw : w ∈ FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K))
    (p k : ℕ) [Fact p.Prime] (τ : K →ₐ[ℚ] Qpbar p)
    (h : finrank ℚ K < p^k) :
    ‖τ w‖ < (p : ℝ)^k := by
  by_contra! hlarge
  let v (σ : K →ₐ[ℚ] Qpbar p) := (PPlace.ofHom p σ.toRingHom).val
  let z (u : FinPlace K) : K := if u = v τ then ((p : K)^k)⁻¹ else 0
  have hz (u : FinPlace K) :
      ‖algebraMap K u.place.Completion (z u)‖ ≤ u.radius (dual K) := by
    unfold z
    split
    · subst u
      rw [Place.norm_algebraMap]
      refine le_trans ?_ ((v τ).abv_le_radius hw)
      simp [v, norm_p, inv_pow]
      exact hlarge
    · simpa using u.radius_nonneg (dual K)

  obtain ⟨x, hx, hx'⟩ := FinPlace.approx_fracIdeal
    (by exact FractionalIdeal.dual_ne_zero _ _ one_ne_zero) _ hz
    (Set.finite_range v) (fun _ _ ↦ zero_lt_one)
  have H : ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))‖ ≤ 1 := by
    rw [← sub_add_cancel (∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))) (∑ σ : K →ₐ[ℚ] Qpbar p, σ x)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (dual_trace_le hx p))
    rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun σ _ ↦ ?_)
    rw [← map_sub]
    have ht := (hx' (v σ) (Set.mem_range_self σ)).le
    rw [← map_sub, Place.norm_algebraMap] at ht
    simpa [v] using ht
  let m := Finset.card {σ | v σ = v τ}
  simp only [z, apply_ite, map_inv₀, map_pow, map_natCast, map_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at H
  have hm : 0 < m := Finset.card_pos.mpr ⟨τ, by simp⟩
  have hm' : m ≤ finrank ℚ K := (Finset.card_le_univ _).trans (AlgHom.card ..).le
  have hp := Fact.out (p := p.Prime)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  apply (hm'.trans_lt h).not_ge
  apply Nat.le_of_dvd hm
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow,
    ← Padic.norm_int_le_pow_iff_dvd, ← norm_algebraMap' (Qpbar p),
    Int.cast_natCast, map_natCast, zpow_neg, zpow_natCast]
  rw [← div_eq_mul_inv, norm_div, norm_pow, norm_p p, inv_pow,
    div_le_one (by positivity)] at H
  exact H

variable {b d : ℕ}

/-- Hypothesis on embeddings outside the bad primes. -/
private def Clean (b : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (p : Nat.Primes), b < p.val → ∀ (τ : K →ₐ[ℚ] Qpbar p) (x), τ x ∈ unram p

private lemma integral_multiple (h : Clean b K) (hK : finrank ℚ K ≤ d)
    {w} (hw : w ∈ dual K) :
    IsIntegral ℤ (↑((b + d + 4).factorial ^ d) * w : K) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  let a : PPlace K p.val := ⟨v, rfl⟩
  let τ : K →ₐ[ℚ] Qpbar p := a.embedding.toRatAlgHom
  rw [show v = a.val from rfl, ← a.norm_embedding, map_mul, map_natCast, norm_mul]
  by_cases he : p.val ≤ b + d + 4
  · have hp := p.property
    have hp' : 0 < (p.val : ℝ) := by exact_mod_cast hp.pos
    have hd : finrank ℚ K < p.val^d :=
      hK.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos he) d
    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    calc
      _ ≤ ((p.val : ℝ)^d)⁻¹ * 1 * (p.val : ℝ)^d := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (dual_small hw _ _ τ hd).le
      _ = 1 := by field_simp
  · refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
    have hs := dual_small hw _ 1 τ (by rw [pow_one]; omega)
    have hl := norm_le_zpow_of_mem_unram (h p (by omega) τ w) 0 (by simpa using hs)
    exact hl.trans (zpow_zero _).le

private lemma discr_le (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    (discr K).natAbs ≤ (b + d + 4).factorial ^ (d * d) := by
  let N := (b + d + 4).factorial ^ d
  have hmem : (N : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [coeIdeal_differentIdeal ℤ ℚ,
      FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
        (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
    intro w hw
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨⟨_, integral_multiple h hK hw⟩, rfl⟩
  obtain ⟨z, hz, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  replace he : z = (N : 𝓞 K) := Subtype.ext (he.trans (map_natCast (algebraMap (𝓞 K) K) N).symm)
  subst z
  have hd := Ideal.absNorm_dvd_norm_of_mem hz
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  rw [pow_mul]
  have hN : 0 < N := pow_pos (Nat.factorial_pos _) _
  exact (Nat.le_of_dvd (pow_pos hN _) hd).trans (Nat.pow_le_pow_right hN hK)

/-! ## Primitive element with explicit bound -/

open mixedEmbedding InfinitePlace
open scoped NNReal ENNReal

private lemma minkowski_upper {N : ℕ} (hK : finrank ℚ K ≤ d)
    (hdisc : (discr K).natAbs ≤ N) :
    minkowskiBound K 1 ≤ N * (2 : ℝ≥0∞)^d := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  refine mul_le_mul' ((mul_le_of_le_one_left' ?_).trans ?_) (by gcongr; norm_num)
  · exact pow_le_one₀ (by positivity) (by simp)
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, NNReal.sqrt_le_iff_le_sq]
  have he : ‖discr K‖₊ = ((discr K).natAbs : ℝ≥0) := by
    ext; simp [Int.norm_eq_abs]
  rw [he, ← Nat.cast_pow, Nat.cast_le]
  exact hdisc.trans (Nat.le_self_pow (by decide) _)

private lemma primitive_of_minkowski_lt {B : ℝ≥0}
    (h : minkowskiBound K 1 < (B : ℝ≥0∞)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ w : InfinitePlace K, w a ≤ (B : ℝ) + 1 := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases hv : v.IsReal
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isReal K hv
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (by simp)⟩
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isComplex K
      (not_isReal_iff_isComplex.mp hv)
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (Real.sqrt_le_iff.mpr
      ⟨by positivity, by linarith [B.coe_nonneg]⟩)⟩

private lemma primitive (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    ∃ x : K, ℚ⟮x⟯ = ⊤ ∧ ∃ f : Polynomial ℤ,
      f.Monic ∧ f.natDegree ≤ d ∧ (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧
      aeval x f = 0 := by
  let r := (b + d + 4).factorial
  have hr : 2 ≤ r := (Nat.self_le_factorial _).trans' (by omega)
  have hr1 : 1 ≤ r := by omega
  have hm : minkowskiBound K 1 ≤ ((r^(d*d+d) : ℕ) : ℝ≥0∞) := by
    apply (minkowski_upper hK (discr_le h hK)).trans
    rw [pow_add, Nat.cast_mul, Nat.cast_pow r d]
    gcongr
    exact_mod_cast hr

  obtain ⟨a, ha, ha'⟩ := primitive_of_minkowski_lt
    (B := ((r^(d*d+d+1) : ℕ) : ℝ≥0))
    (hm.trans_lt (by rw [ENNReal.coe_natCast, Nat.cast_lt]
                     exact Nat.pow_lt_pow_right (by omega) (by omega)))
  have hi := a.isIntegral_coe
  let B := r^(d*d+d+2)
  have hb : ∀ w : InfinitePlace K, w a ≤ (B : ℝ) := fun w ↦
    (ha' w).trans (by
      rw [NNReal.coe_natCast, ← Nat.cast_add_one, Nat.cast_le]
      exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hpoly := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  refine ⟨a, ha, minpoly ℤ (a : K), minpoly.monic hi, ?_, ?_, minpoly.aeval ..⟩
  · rw [Field.primitive_element_iff_minpoly_natDegree_eq,
      hpoly, (minpoly.monic hi).natDegree_map] at ha
    exact ha.trans_le hK
  · intro i
    have hc := Embeddings.coeff_bdd_of_norm_le ((le_iff_le _ _).mp hb) i
    have hB : 1 ≤ B := one_le_pow₀ hr1
    rw [hpoly, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs,
      ← Int.cast_abs, ← Nat.cast_natAbs, max_eq_left (show (1 : ℝ) ≤ B by exact_mod_cast hB),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at hc
    apply hc.trans
    calc
      _ ≤ B^d * r^d := by
        gcongr
        exact (Nat.choose_le_two_pow ..).trans (by gcongr)
      _ ≤ r ^ ((d+4)^4) := by
        unfold B
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right hr1
        ring_nf
        omega

/-! ## Galois formulation -/

open IntermediateField

private def GoodSubgroup (b d : ℕ) (H : Subgroup GQ) : Prop :=
  IsOpen (H : Set GQ) ∧ H.index ≤ d ∧
    ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g ∈ inertia p, resQ ι g ∈ H

private lemma bounded' (H : Subgroup GQ) (h : GoodSubgroup b d H) :
    ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
      (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
      ∀ σ : GQ, σ x = x ↔ σ ∈ H := by
  let L := fixedField H
  have he : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen h.1⟩
  have : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h.1)
  have : NumberField L := .mk
  have hd : finrank ℚ L ≤ d :=
    (finrank_eq_fixingSubgroup_index (E' := qbar) L).trans_le (by rw [he]; exact h.2.1)
  have hc : Clean b L := by
    intro p hp τ x
    let := τ.toRingHom.toAlgebra
    let i : qbar →ₐ[L] Qpbar p := IsAlgClosed.lift
    have hx : i.toRingHom x.val = τ x := i.commutes x
    rw [mem_unram, ← hx]
    intro g hg
    rw [← resQ_apply, (mem_fixedField_iff ..).mp x.prop _ (h.2.2 p hp _ g hg)]
  obtain ⟨x, hgen, f, hm, hd', hb, hx⟩ := primitive hc hd
  refine ⟨f, x.val, hm, hd', hb, (aeval_algebraMap_eq_zero_iff qbar x f).mpr hx, fun σ ↦ ?_⟩
  refine ⟨fun hσ ↦ ?_, (mem_fixedField_iff ..).mp x.prop σ⟩
  rw [← he, L.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : (⟨y, hy⟩ : L) ∈ ℚ⟮x⟯ := by rw [hgen]; trivial
  let i := L.val.comp ℚ⟮x⟯.val
  have hi : σ.toAlgHom.comp i = i := adjoin_algHom_ext ℚ (by rintro _ rfl; exact hσ)
  exact DFunLike.congr_fun hi ⟨_, hy'⟩

private lemma finite_good (b d : ℕ) : {H | GoodSubgroup b d H}.Finite := by
  let B := (hermiteBound b d : ℤ)
  refine ((bUnion_roots_finite (algebraMap ℤ qbar) d (Set.finite_Icc (-B) B)).image
    (MulAction.stabilizer GQ)).subset ?_
  intro H h
  obtain ⟨f, x, hm, hd, hb, hx, he⟩ := bounded' H h
  refine ⟨x, Set.mem_iUnion₂.mpr ⟨f, ⟨hd, fun i ↦ ?_⟩, ?_⟩,
    Subgroup.ext (fun σ ↦ he σ)⟩
  · rw [Set.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hb i)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hm.map _).ne_zero,
      IsRoot, eval_map, ← aeval_def]
    exact hx

public theorem assemblyStep : Hermite where
  bounded _ _ H hH hi hun := bounded' H ⟨hH, hi, hun⟩
  finite K _ b d := by
    obtain ⟨B, hB⟩ := (((eventually_cofinite.mp (eventually_inertia_le K)).image
      (fun p : Nat.Primes ↦ p.val)).bddAbove)
    let U := GK K
    refine ((finite_good (max B b) (d * U.index)).image
      (fun H ↦ H.subgroupOf U)).subset ?_
    rintro H ⟨hH, hi, hun⟩
    refine ⟨H.map U.subtype, ⟨?_, ?_, ?_⟩,
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective H⟩
    · exact (isOpen_GK K).isOpenMap_subtype_val _ hH
    · rw [Subgroup.index_map_subtype]
      exact Nat.mul_le_mul_right _ hi
    · intro p hp ι g hg
      have he : ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
        by_contra hc
        have : p.val ≤ B := hB ⟨p, hc, rfl⟩
        omega
      exact ⟨_, hun p (by omega) ι ⟨g, he ι hg⟩ hg, rfl⟩

end Hermite

end OAI.NumberTheory.Transcendence.Arith
