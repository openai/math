module

public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import Mathlib.RingTheory.Idempotents
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import Mathlib.RingTheory.Valuation.Integral


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

open Filter Arith.Local
open scoped RestrictedProduct

abbrev AuxPrime (p : ℕ) := {ℓ : Nat.Primes // ℓ.val ≠ p}

abbrev AuxPrime.num {p : ℕ} (ℓ : AuxPrime p) := ℓ.val.val

abbrev Adp (p : ℕ) :=
  Πʳ (ℓ : AuxPrime p), [ℚ_[ℓ.num], PadicInt.subring ℓ.num]

abbrev GAdp (p : ℕ) :=
  Πʳ (ℓ : AuxPrime p), [Qpbar ℓ.num, integers (Qpbar ℓ.num)]

variable {p : ℕ}

instance auxPrimeNonempty (p : ℕ) : Nonempty (AuxPrime p) := by
  obtain ⟨ℓ, hℓ, h⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨⟨⟨ℓ, h⟩, Nat.ne_of_gt hℓ⟩⟩

lemma AuxPrime.tendsto :
    Tendsto (Subtype.val : AuxPrime p → Nat.Primes) cofinite cofinite :=
  Subtype.val_injective.tendsto_cofinite

namespace Adp

lemma ext {x y : Adp p} (h : ∀ ℓ, x ℓ = y ℓ) : x = y :=
  RestrictedProduct.ext _ _ h

lemma integral (x : Adp p) : ∀ᶠ ℓ in cofinite, ‖x ℓ‖ ≤ 1 :=
  x.2

def rat (p : ℕ) : ℚ →+* Adp p where
  toFun q := ⟨(fun ℓ => algebraMap ℚ ℚ_[ℓ.num] q), by
    have h := primes_eventually_padic_le_one (isAlgebraic_algebraMap (A := ℚ) q)
    exact (AuxPrime.tendsto.eventually h).mono fun _ hu => hu (algebraMap _ _)⟩
  map_one' := ext fun ℓ => map_one (algebraMap ℚ ℚ_[ℓ.num])
  map_mul' x y := ext fun ℓ => map_mul (algebraMap ℚ ℚ_[ℓ.num]) x y
  map_zero' := ext fun ℓ => map_zero (algebraMap ℚ ℚ_[ℓ.num])
  map_add' x y := ext fun ℓ => map_add (algebraMap ℚ ℚ_[ℓ.num]) x y

instance : Algebra ℚ (Adp p) := (rat p).toAlgebra

def eval (ℓ : AuxPrime p) : Adp p →ₐ[ℚ] ℚ_[ℓ.num] :=
  { RestrictedProduct.evalRingHom _ ℓ with commutes' := fun _ => rfl }

lemma eval_apply (ℓ : AuxPrime p) (x : Adp p) : eval ℓ x = x ℓ := rfl

def ints (p : ℕ) : ((ℓ : AuxPrime p) → ℤ_[ℓ.num]) →+* Adp p where
  toFun x := ⟨fun ℓ => x ℓ, Eventually.of_forall fun ℓ => (x ℓ).2⟩
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl

lemma ints_apply (x : (ℓ : AuxPrime p) → ℤ_[ℓ.num]) (ℓ : AuxPrime p) :
    ints p x ℓ = (x ℓ : ℚ_[ℓ.num]) := rfl

def zhat (p : ℕ) : ZHat →+* Adp p :=
  (ints p).comp (RingHom.pi fun ℓ => ZHat.proj ℓ.val)

lemma zhat_apply (x : ZHat) (ℓ : AuxPrime p) :
    zhat p x ℓ = (x ℓ.val : ℚ_[ℓ.num]) := rfl

instance : Nontrivial (Adp p) :=
  (eval (Classical.arbitrary (AuxPrime p))).toRingHom.domain_nontrivial

instance : IsReduced (Adp p) :=
  ⟨fun _ hx => ext fun ℓ => isNilpotent_iff_eq_zero.mp (hx.map (eval ℓ))⟩

end Adp

namespace GAdp

lemma ext {x y : GAdp p} (h : ∀ ℓ, x ℓ = y ℓ) : x = y :=
  RestrictedProduct.ext _ _ h

lemma integral (x : GAdp p) : ∀ᶠ ℓ in cofinite, ‖x ℓ‖ ≤ 1 :=
  x.2.mono fun _ => mem_integers.mp

def emb (ℓ : AuxPrime p) := algebraMap ℚ_[ℓ.num] (Qpbar ℓ.num)

def inclHom (p : ℕ) : Adp p →+* GAdp p where
  toFun x := ⟨fun ℓ => emb ℓ (x ℓ), x.integral.mono fun ℓ h =>
    mem_integers.mpr (by simpa only [emb, norm_algebraMap'])⟩
  map_one' := ext fun ℓ => map_one (emb ℓ)
  map_mul' x y := ext fun ℓ => map_mul (emb ℓ) (x ℓ) (y ℓ)
  map_zero' := ext fun ℓ => map_zero (emb ℓ)
  map_add' x y := ext fun ℓ => map_add (emb ℓ) (x ℓ) (y ℓ)

instance : Algebra ℚ (GAdp p) :=
  ((inclHom p).comp (algebraMap ℚ _)).toAlgebra

def incl (p : ℕ) : Adp p →ₐ[ℚ] GAdp p :=
  { inclHom p with commutes' := fun _ => rfl }

lemma incl_apply (x : Adp p) (ℓ : AuxPrime p) :
    incl p x ℓ = algebraMap ℚ_[ℓ.num] (Qpbar ℓ.num) (x ℓ) := rfl

lemma incl_injective : Function.Injective (incl p) :=
  fun _ _ h => Adp.ext fun ℓ => (emb ℓ).injective
    (congrArg (fun x : GAdp p => x ℓ) h)

def eval (ℓ : AuxPrime p) : GAdp p →ₐ[ℚ] Qpbar ℓ.num :=
  { RestrictedProduct.evalRingHom _ ℓ with
    commutes' := fun q =>
      (IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ.num] (Qpbar ℓ.num) q).symm }

lemma eval_apply (ℓ : AuxPrime p) (x : GAdp p) : eval ℓ x = x ℓ := rfl

def coeff (σ : (ℓ : AuxPrime p) → qbar →+* Qpbar ℓ.num) :
    qbar →+* GAdp p where
  toFun x := ⟨fun ℓ => σ ℓ x, by
    have h := primes_eventually_norm_le_one.{0}
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)
    exact (AuxPrime.tendsto.eventually h).mono fun ℓ hℓ =>
      mem_integers.mpr (hℓ _ (σ ℓ))⟩
  map_one' := ext fun ℓ => map_one (σ ℓ)
  map_mul' x y := ext fun ℓ => map_mul (σ ℓ) x y
  map_zero' := ext fun ℓ => map_zero (σ ℓ)
  map_add' x y := ext fun ℓ => map_add (σ ℓ) x y

lemma coeff_apply (σ : (ℓ : AuxPrime p) → qbar →+* Qpbar ℓ.num)
    (x : qbar) (ℓ : AuxPrime p) :
    coeff σ x ℓ = σ ℓ x := rfl

instance : Nontrivial (GAdp p) :=
  (eval (Classical.arbitrary (AuxPrime p))).toRingHom.domain_nontrivial

instance : IsReduced (GAdp p) :=
  ⟨fun _ hx => ext fun ℓ => isNilpotent_iff_eq_zero.mp (hx.map (eval ℓ))⟩

end GAdp

/-! ### Primitive tuples and partitions -/

variable {I : Type*} [Fintype I]

private theorem exists_partition_aux {L : Type*} {K : L → Type*}
    [∀ ℓ, NormedField (K ℓ)]
    {R : Type*} [CommRing R] (π : (ℓ : L) → R →+* K ℓ)
    (ext : ∀ {x y : R}, (∀ ℓ, π ℓ x = π ℓ y) → x = y)
    (lift : ∀ a : ∀ ℓ, K ℓ, (∀ᶠ ℓ in cofinite, ‖a ℓ‖ ≤ 1) →
      ∃ b, ∀ ℓ, π ℓ b = a ℓ)
    (x : I → R) (j : L → I)
    (h : ∀ ℓ, π ℓ (x (j ℓ)) ≠ 0)
    (ha : ∀ᶠ ℓ in cofinite, 1 ≤ ‖π ℓ (x (j ℓ))‖) :
    ∃ e, CompleteOrthogonalIdempotents e ∧ ∀ i, x i ∣ e i := by
  classical
  have (i : I) : ∃ e : R, x i ∣ e ∧ ∀ ℓ, π ℓ e = if j ℓ = i then 1 else 0 := by
    obtain ⟨y, hy⟩ := lift (fun ℓ => if j ℓ = i then (π ℓ (x (j ℓ)))⁻¹ else 0)
      (ha.mono fun ℓ hℓ => by
        split
        · rw [norm_inv]
          exact inv_le_one_of_one_le₀ hℓ
        · simp)
    refine ⟨x i * y, dvd_mul_right _ _, fun ℓ => ?_⟩
    rw [map_mul, hy]
    split
    · subst i
      exact mul_inv_cancel₀ (h ℓ)
    · simp
  choose e hd he using this
  refine ⟨e, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩, hd⟩
  · intro a b hab
    apply ext
    intro ℓ
    rw [map_mul, he, he, map_zero]
    split
    · subst a
      simp [hab]
    · simp
  · apply ext
    intro ℓ
    simp [map_sum, he]

theorem Adp.primitive (x : I → Adp p)
    (h : ∀ ℓ, ∃ i, x i ℓ ≠ 0)
    (ha : ∀ᶠ ℓ in cofinite, ∃ i, 1 ≤ ‖x i ℓ‖) :
    1 ∈ Ideal.span (Set.range x) := by
  have (ℓ : AuxPrime p) : ∃ i, x i ℓ ≠ 0 ∧ ((∃ i, 1 ≤ ‖x i ℓ‖) → 1 ≤ ‖x i ℓ‖) := by
    by_cases h' : ∃ i, 1 ≤ ‖x i ℓ‖
    · obtain ⟨i, hi⟩ := h'
      exact ⟨i, norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi), fun _ => hi⟩
    · obtain ⟨i, hi⟩ := h ℓ
      exact ⟨i, hi, fun hh => (h' hh).elim⟩
  choose j hj hj' using this
  obtain ⟨e, he, hd⟩ := exists_partition_aux
    (fun ℓ => (Adp.eval ℓ).toRingHom)
    (fun h => Adp.ext h)
    (fun a ha => ⟨⟨a, ha⟩, fun _ => rfl⟩)
    x j hj (ha.mono hj')
  rw [← he.complete]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mem_of_dvd _ (hd i) (Ideal.subset_span (Set.mem_range_self _))

private theorem exists_one_le_aux {K : Type*} [NormedField K] [IsUltrametricDist K]
    (f : I → K) (h : ∑ i, f i = 1) :
    ∃ i, 1 ≤ ‖f i‖ := by
  classical
  by_contra! hn
  have (s : Finset I) : ‖∑ i ∈ s, f i‖ < 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt (hn _) ih)
  simpa [h] using this Finset.univ

namespace GAdp

/-- Geometric adele ring has the partition property: finite covers of Spec by
basic opens admit subordinate partitions of unity by idempotents. -/
theorem partition (x : I → GAdp p) (h : 1 ∈ Ideal.span (Set.range x)) :
    ∃ e, CompleteOrthogonalIdempotents e ∧ ∀ i, x i ∣ e i := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have (ℓ : AuxPrime p) : ∃ i, 1 ≤ ‖eval ℓ (c i * x i)‖ :=
    exists_one_le_aux _ (by rw [← map_sum, hc, map_one])
  choose j hj using this
  obtain ⟨e, he, hd⟩ := exists_partition_aux
    (fun ℓ => (eval ℓ).toRingHom)
    (fun h => ext h)
    (fun a ha => ⟨⟨a, ha.mono fun _ => mem_integers.mpr⟩, fun _ => rfl⟩)
    (fun i => c i * x i) j
    (fun ℓ => norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hj ℓ)))
    (Eventually.of_forall hj)
  exact ⟨e, he, fun i => dvd_trans (dvd_mul_left _ _) (hd i)⟩

/-! ### Monic polynomials -/

open Polynomial

private theorem integral_root_aux (ℓ : AuxPrime p)
    {f : Polynomial (Qpbar ℓ.num)} (hm : f.Monic)
    (he : ∀ n ∈ f.support, ‖f.coeff n‖ ≤ 1)
    {x} (hx : f.IsRoot x) :
    x ∈ integers (Qpbar ℓ.num) := by
  let v := NormedField.valuation (K := Qpbar ℓ.num)
  let S := v.integer
  have hs : (f.coeffs : Set (Qpbar ℓ.num)) ⊆ S := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    exact he n hn
  have hi : IsIntegral S x := by
    refine ⟨f.toSubring S hs, (monic_toSubring ..).mpr hm, ?_⟩
    rw [← Polynomial.eval_map]
    change Polynomial.eval x ((f.toSubring S hs).map S.subtype) = 0
    rw [map_toSubring]
    exact hx
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hi

/-- Monic polynomials of positive degree over the geometric adele ring
have roots. -/
theorem exists_root {f : Polynomial (GAdp p)} (hm : f.Monic) (hd : 0 < f.natDegree) :
    ∃ x, f.IsRoot x := by
  have (ℓ : AuxPrime p) : ∃ x, (f.map (eval ℓ).toRingHom).IsRoot x :=
    IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp
      (by rw [hm.natDegree_map]; exact hd)))
  choose x hx using this
  have he : ∀ᶠ ℓ in cofinite, ∀ n ∈ f.support, ‖(f.coeff n) ℓ‖ ≤ 1 :=
    (eventually_all_finset _).mpr fun n _ => (f.coeff n).integral
  let y : GAdp p := ⟨x, he.mono fun ℓ hℓ =>
    integral_root_aux ℓ (hm.map _) (fun n hn => by
      rw [coeff_map]
      exact hℓ _ (support_map_subset _ _ hn)) (hx ℓ)⟩
  refine ⟨y, ext fun ℓ => ?_⟩
  change (eval ℓ).toRingHom (f.eval y) = 0
  rw [← eval_map_apply]
  exact hx ℓ

end GAdp
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces
