module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
public import OAI.NumberTheory.Transcendence.Modularity.CNL.UniformContraction
import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
import OAI.NumberTheory.Transcendence.Modularity.CNL.Regular
import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthSeries

/-!
# The volume estimate

In a mixed-characteristic domain of dimension `d+1`, killing an
element of order `< n` leaves only `O(n N^d)` length at depth `N`.
(Here in the compact Hausdorff Noetherian local setting over a DVR.)
Contract to a regular subring by uniform contraction; in the
regular case compare with killing a power of a parameter.

Discharges the `VolumeLoss` node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace VolumeAux

open Function IsLocalRing Orders

variable (O : Type) [CommRing O]
variable {A : Type} [CommRing A] [Algebra O A]

/-- Colength computed over the coefficient base. -/
abbrev col (I : Ideal A) := Module.length O (A ⧸ I)

lemma anti : Antitone (col (A := A) O) := fun _ _ h ↦
  Volume.Growth.length_quotient_le (AlgHom.id O A) surjective_id h

lemma residual (I : Ideal A) (a : A) :
    col O I = col O (I.colon {a}) + col O (I ⊔ Ideal.span {a}) := by
  let f := ((I.colon {a}).mapQ I (LinearMap.mulRight A a)
    (fun _ h ↦ Submodule.mem_colon_singleton.mp h)).restrictScalars O
  have h : I ≤ I ⊔ Ideal.span {a} := le_sup_left
  refine Module.length_eq_add_of_exact f (Ideal.Quotient.factorₐ O h).toLinearMap
    ((injective_iff_map_eq_zero f).mpr (Ideal.Quotient.mk_surjective.forall.mpr fun b hb ↦ ?_))
    (Ideal.Quotient.factor_surjective h)
    (Ideal.Quotient.mk_surjective.forall.mpr fun c ↦ ?_)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp hb))
  · rw [Set.mem_range, Ideal.Quotient.mk_surjective.exists]
    change Ideal.Quotient.mk _ c = 0 ↔ ∃ b, Ideal.Quotient.mk I (b*a) = _
    simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq, Submodule.mem_sup,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by simpa [mul_comm]⟩
    · rintro ⟨b, hb⟩
      exact ⟨_, neg_mem hb, _, ⟨b, mul_comm b a⟩, by abel⟩

lemma le_colon (I : Ideal A) (a) : I ≤ I.colon {a} :=
  fun _ h ↦ Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ h)

lemma power {I : Ideal A} {a : A} {n : ℕ} (h : a ^ n ∈ I) :
    col O I ≤ n * col O (I ⊔ Ideal.span {a}) := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero, ← Ideal.eq_top_iff_one] at h
    rw [h, Nat.cast_zero, zero_mul, col, nonpos_iff_eq_zero,
      Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]
  | succ n ih =>
    rw [residual O I a, Nat.cast_succ, add_mul, one_mul]
    rw [pow_succ] at h
    have h' : a ^ n ∈ I.colon {a} := Submodule.mem_colon_singleton.mpr h
    refine add_le_add ((ih h').trans ?_) le_rfl
    gcongr
    exact anti O (sup_le_sup (le_colon I a) le_rfl)

lemma span_succ {d} (x : Fin (d+1) → A) :
    Ideal.span (Set.range x) = Ideal.span {x 0} ⊔ Ideal.span (Set.range (Fin.tail x)) := by
  rw [← Ideal.span_insert, ← Fin.range_cons, Fin.cons_self_tail]

lemma powers {I : Ideal A} {d N : ℕ} (x : Fin d → A) (h : ∀ i, x i ^ N ∈ I) :
    col O I ≤ N ^ d * col O (I ⊔ Ideal.span (Set.range x)) := by
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    refine (power O (h 0)).trans ?_
    rw [span_succ, ← sup_assoc, pow_succ', mul_assoc]
    gcongr
    exact ih _ (fun i ↦ Submodule.mem_sup_left (h i.succ))

section
variable [IsRegularLocalRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CompactSpace A] [T2Space A]

local notation "𝔪" => maximalIdeal A

lemma finite_col (N : ℕ) : col O (𝔪 ^ N) ≠ ⊤ := by
  have := finiteQuotient A N
  exact Module.length_ne_top

lemma compare {N s : ℕ} {a b : A} (ha : HasOrder a s) (hb : b ∈ 𝔪 ^ s) :
    col O (𝔪 ^ N ⊔ Ideal.span {a}) ≤ col O (𝔪 ^ N ⊔ Ideal.span {b}) := by
  apply (ENat.add_le_add_iff_left
    (ne_top_of_le_ne_top (finite_col O N) (anti O (le_colon (𝔪 ^ N) a)))).mp
  rw [← residual, residual O _ b]
  refine add_le_add (anti O ?_) le_rfl
  intro x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hx ⊢
  rcases le_total N s with h | h
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right h hb)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact mul_pow_mem hb (ha.cancel hx)

lemma regular_bound {d N n : ℕ} (hd : embeddingDim A = d+1)
    {I : Ideal A} (hN : 𝔪 ^ N ≤ I) (hn : ¬ I ≤ 𝔪 ^ n) :
    col O I ≤ n * (N ^ d * col O 𝔪) := by
  obtain ⟨x, hx⟩ := hd ▸ params A
  have hx' (i) : x i ∈ 𝔪 := hx.le (Ideal.subset_span (Set.mem_range_self _))
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp hn
  obtain ⟨s, hs, hao⟩ := exists_order_lt ha'
  let J := 𝔪 ^ N ⊔ Ideal.span {x 0 ^ s}
  let K := J ⊔ Ideal.span {x 0}
  calc
    _ ≤ col O (𝔪 ^ N ⊔ Ideal.span {a}) := anti O (sup_le hN (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr ha)))
    _ ≤ col O J := compare O hao (Ideal.pow_mem_pow (hx' _) _)
    _ ≤ s * col O K := power O (Submodule.mem_sup_right (Ideal.subset_span rfl))
    _ ≤ _ := by
      gcongr
      refine (powers O (Fin.tail x) (N := N) (I := K) (fun i ↦
        Submodule.mem_sup_left (Submodule.mem_sup_left
          (Ideal.pow_mem_pow (hx' i.succ) _)))).trans ?_
      gcongr
      exact anti O (by rw [← hx, span_succ]; exact sup_le_sup le_sup_right le_rfl)

end

variable (A) in
lemma finite_bound (R : Type) [CommRing R] [Algebra O R] [Algebra A R] [IsScalarTower O A R]
    [Module.Finite A R] :
    ∃ m : ℕ, ∀ I : Ideal R, col O I ≤ m * col O (I.comap (algebraMap A R)) := by
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := R)
  refine ⟨m, fun I ↦ ?_⟩
  let J := I.comap (algebraMap A R)
  let g : (A ⧸ J) →ₐ[O] R ⧸ I :=
    Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom _ _ _) le_rfl
  let f : (Fin m → (A ⧸ J)) →ₗ[O] R ⧸ I := ∑ i,
    LinearMap.mulRight O (Ideal.Quotient.mk I (y i)) ∘ₗ g.toLinearMap ∘ₗ LinearMap.proj i
  have hf : Surjective f := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (x := x) A).mp (hy.ge trivial)
    refine ⟨fun i ↦ Ideal.Quotient.mk J (c i), ?_⟩
    unfold f
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    rfl
  simpa only [Volume.Growth.length_pi, Fintype.card_fin] using Module.length_le_of_surjective f hf

lemma finite_volume [IsRegularLocalRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] [CharZero A]
    {d d' : ℕ} (hd : embeddingDim A = d+1) (hdd : d ≤ d')
    (R : CNL O) [IsDomain R] [Algebra A R] [IsScalarTower O A R] [Module.Finite A R] :
    ∃ C : ℕ, ∀ (N : ℕ), 0 < N → ∀ (n : ℕ) (I : Ideal R),
      maximalIdeal R ^ N ≤ I → ¬ I ≤ maximalIdeal R ^ n →
      col O I ≤ (C * n * N ^ d' : ℕ) := by
  obtain ⟨m, hm⟩ := finite_bound O A R
  obtain ⟨B, hB⟩ := uniform_contraction A R
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (finite_col (A := A) O 1)
  rw [pow_one] at hr
  refine ⟨m * B * r, fun N hN n I hl hn ↦ ?_⟩
  have hl' : maximalIdeal A ^ N ≤ I.comap (algebraMap A R) :=
    fun _ hx ↦ hl (map_mem_pow _ hx)
  have hn' : ¬ I.comap (algebraMap A R) ≤ maximalIdeal A ^ (B * n) :=
    fun h ↦ hn ((hB n I h).trans (Ideal.map_le_iff_le_comap.mpr (fun _ hx ↦ map_mem_pow _ hx)))
  refine (hm I).trans ((mul_le_mul_right (regular_bound O hd hl' hn') _).trans ?_)
  rw [← hr]
  norm_cast
  rw [show m * (B * n * (N ^ d * r)) = m * B * r * n * N ^ d by ring]
  gcongr

end VolumeAux

open scoped MvPowerSeries.WithPiTopology

theorem VolumeLoss.assemblyStep : VolumeLoss where
  bound {O} _ _ _ _ _ _ _ _ R _ hi d hd := by
    have := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
    obtain ⟨e, f, -, hf, fin, -⟩ := normalization R dense_univ
    let A := MvPowerSeries (Fin e) O
    have dim : ringKrullDim R = ringKrullDim A :=
      dim_eq_of_integral f.toRingHom fin.to_isIntegral hf
    have hd' : ringKrullDim A = e + 1 := by
      rw [mvPowerSeries_dim, IsDiscreteValuationRing.ringKrullDim_eq_one, Nat.card_fin, add_comm]
    rw [dim, hd'] at hd
    let : Algebra A R := f.toRingHom.toAlgebra
    have : IsScalarTower O A R := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
    have : Module.Finite A R := fin
    have : IsRegularLocalRing A := mvPowerSeries_regular _ _
    have : CharZero A := charZero_of_injective_ringHom (MvPowerSeries.C_injective (R := O))
    rw [IsRegularLocalRing.dim_eq] at hd'
    have he : e+1 ≤ d+1 := by exact_mod_cast hd
    exact VolumeAux.finite_volume (A := A) O (by exact_mod_cast hd') (Nat.le_of_succ_le_succ he) R

end OAI.NumberTheory.Transcendence.Modularity.CNL
