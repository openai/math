module
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Base fields for XL

Convenient choices of fields and embeddings, especially local-global
compatibility. No need for a topology/absolute value on the global
algebraic closure QB: use embeddings at places.
-/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North

/-- Global Qbar. -/
def QB : Type := AlgebraicClosure ℚ

@[no_expose] instance : Field QB := inferInstanceAs (Field (AlgebraicClosure ℚ))
instance : CharZero QB := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosure ℚ QB := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ
instance : IsAlgClosed QB := IsAlgClosure.isAlgClosed ℚ

open Cardinal in
instance : Countable QB := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ QB

@[no_expose] instance : Algebra QB ℂ := (IsAlgClosed.lift : QB →ₐ[ℚ] ℂ).toRingHom.toAlgebra

abbrev arch : QB →+* ℂ := algebraMap QB ℂ

/-- Algebraic closure of ℚp. -/
def QL (p : Nat.Primes) : Type := PadicAlgCl p

variable (p : Nat.Primes)

@[no_expose] instance : NontriviallyNormedField (QL p) :=
  inferInstanceAs (NontriviallyNormedField (PadicAlgCl p))
instance : CharZero (QL p) := inferInstanceAs (CharZero (PadicAlgCl p))
@[no_expose] instance : NormedAlgebra ℚ_[p] (QL p) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosure ℚ_[p] (QL p) := inferInstanceAs (IsAlgClosure ℚ_[p] (PadicAlgCl p))
instance : IsAlgClosed (QL p) := IsAlgClosure.isAlgClosed ℚ_[p]
instance : IsUltrametricDist (QL p) := inferInstanceAs (IsUltrametricDist (PadicAlgCl p))

@[no_expose] instance : Algebra ℤ_[p] (QL p) :=
  Algebra.compHom (QL p) (algebraMap ℤ_[p] ℚ_[p])

instance : IsScalarTower ℤ_[p] ℚ_[p] (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

open Cardinal Filter Topology

lemma mk_closure_le_pow {A B : Type} [MetricSpace B]
    (i : A → B) (hi : DenseRange i) : #B ≤ #A ^ ℵ₀ := by
  have (b : B) : ∃ s : ℕ → A, Tendsto (i ∘ s) atTop (𝓝 b) := by
    obtain ⟨t, h, ht⟩ := mem_closure_iff_seq_limit.mp (hi b)
    choose s hs using h
    exact ⟨s, by rw [show i ∘ s = t from funext hs]; exact ht⟩
  choose s hs using this
  have hinj : Function.Injective s :=
    fun x y h => tendsto_nhds_unique (hs x) (h.symm ▸ hs y)
  simpa using mk_le_of_injective hinj

lemma mk_padic : #ℚ_[p] = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  simpa using mk_closure_le_pow _ (Padic.denseRange_ratCast p)

lemma mk_QL : #(QL p) = 𝔠 := by
  apply le_antisymm
  · simpa only [mk_padic p, max_eq_left aleph0_lt_continuum.le] using
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (QL p)
  rw [← mk_padic p]
  exact mk_le_of_injective (algebraMap ℚ_[p] (QL p)).injective

lemma sky_isomorphism {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (h : #K = 𝔠) : Nonempty (ℂ ≃ₐ[ℚ] K) := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* K) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simp [aleph0_lt_continuum]) (Cardinal.eq.mp (by simp [h]))
  exact ⟨{ e with commutes' := fun r => by simp }⟩

def beam : ℂ ≃ₐ[ℚ] QL p := (sky_isomorphism (mk_QL p)).some

@[no_expose] instance : Algebra QB (QL p) :=
  ((beam p).toAlgHom.toRingHom.comp arch).toAlgebra

abbrev via : QB →+* QL p := algebraMap QB (QL p)

lemma beam_arch (x : QB) : beam p (arch x) = via p x := by rfl
