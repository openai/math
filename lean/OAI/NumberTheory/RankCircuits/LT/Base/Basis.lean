module
public import OAI.NumberTheory.RankCircuits.LT.Base.Block
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Trace.Basic

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace B
open Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

private lemma find_trace (x : B K r) :
    ∃ y, algebraMap (Ground r) (Air r) y = ∑ a : Emb K, x a := by
  apply (Air.fixed r _).mpr
  intro g
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm (airLoc r g)) _ _
    (fun a => (x.equiv g a).symm)

def trace (r : Row) : B K r →ₗ[Ground r] Ground r where
  toFun x := (find_trace x).choose
  map_add' x y := by
    apply (algebraMap _ (Air r)).injective
    rw [map_add, (find_trace _).choose_spec, (find_trace _).choose_spec, (find_trace _).choose_spec]
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    apply (algebraMap _ (Air r)).injective
    rw [RingHom.id_apply, smul_eq_mul, map_mul, (find_trace _).choose_spec,
      (find_trace _).choose_spec, Finset.mul_sum]
    simp [Algebra.smul_def]

lemma trace_eq (x : B K r) :
    algebraMap _ (Air r) (trace r x) = ∑ a : Emb K, x a := (find_trace x).choose_spec


lemma trace_diag (r : Row) (x : K) :
    trace r (diag r x) = (Algebra.trace ℚ K x : Ground r) := by
  apply (algebraMap _ (Air r)).injective
  rw [trace_eq, map_ratCast]
  simp only [diag_apply, ← map_sum]
  rw [Fintype.sum_equiv Emb.alg _ (fun a => a x) (by intro; rfl),
    ← trace_eq_sum_embeddings, eq_ratCast, map_ratCast]

lemma trace_separates {x : B K r} (h : ∀ y : K, trace r (x * diag r y) = 0) : x = 0 := by
  let i (a : Emb K) : K →* Air r := ((liftAir r).comp a.hom).toMonoidHom
  have hi : Function.Injective i :=
    fun _ _ e => Emb.ext fun z => (liftAir r).injective (DFunLike.congr_fun e z)
  have hz := (linearIndependent_monoidHom K (Air r)).comp i hi
  ext a
  rw [zero_apply]
  refine Fintype.linearIndependent_iff.mp hz x.ap ?_ a
  ext z
  have := congrArg (algebraMap _ (Air r)) (h z)
  simpa [trace_eq,i] using this

lemma diag_qsmul (r : Row) (q : ℚ) (x : K) :
    diag r (q • x) = (q : Ground r) • diag r x := by
  ext
  simp [Algebra.smul_def]

section
variable (r : Row) {ι : Type*} [Fintype ι] (b : Basis ι ℚ K)

lemma test_zero {x : B K r} (h : ∀ i, trace r (x * diag r (b i)) = 0) : x = 0 := by
  apply trace_separates
  intro y
  rw [← b.sum_repr y, map_sum]
  simp [diag_qsmul, Finset.mul_sum, h]

private def coords : B K r →ₗ[Ground r] (ι → Ground r) where
  toFun x i := trace r (x * diag r (b.traceDual i))
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp

private lemma coords_diag (i j : ι) :
    coords r b (diag r (b i)) j = if i = j then 1 else 0 := by
  simp [coords, ← map_mul, trace_diag, b.trace_mul_traceDual]
  split <;> simp

private lemma coords_bijective : Function.Bijective (coords r b) := by
  constructor
  · exact (injective_iff_map_eq_zero _).mpr fun x h => test_zero r b.traceDual fun i =>
      congrFun h i
  · intro c
    refine ⟨∑ i, c i • diag r (b i), ?_⟩
    ext
    simp [coords_diag]

def basis : Basis ι (Ground r) (B K r) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective _ (coords_bijective r b))


lemma basis_repr (x : B K r) (i : ι) :
    (basis r b).repr x i = trace r (x * diag r (b.traceDual i)) := by rfl

lemma basis_apply (i : ι) : basis r b i = diag r (b i) := by
  apply (basis r b).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply]
  exact (coords_diag r b i j).symm
end

instance : FiniteDimensional (Ground r) (B K r) :=
  Module.Finite.of_basis (basis r (finBasis ℚ K))

instance : FiniteDimensional ℝ (B K none) := instFiniteDimensionalGround (r:=none)
instance {p : Nat.Primes} : FiniteDimensional ℚ_[p] (B K (some p)) :=
  instFiniteDimensionalGround (r:=some p)

instance : ProperSpace (B K r) := FiniteDimensional.proper (Ground r) _

lemma finrank (K : Type) [Field K] [NumberField K] (r : Row) :
    Module.finrank (Ground r) (B K r) = Module.finrank ℚ K := by
  simpa using finrank_eq_card_basis (basis r (finBasis ℚ K))

@[fun_prop] lemma continuous_trace : Continuous (trace r (K:=K)) :=
  (trace r).continuous_of_finiteDimensional

lemma dense (K : Type) [Field K] [NumberField K] (r : Row) :
    DenseRange (diag r (K:=K)) := by
  let b := finBasis ℚ K
  have h (c : Fin (Module.finrank ℚ K) → Ground r) :
      ∑ i, c i • basis r b i ∈ closure (Set.range (diag r)) := by
    refine DenseRange.induction_on (DenseRange.piMap fun _ => Ground.dense r) c
      (isClosed_closure.preimage (by fun_prop)) ?_
    exact fun a => subset_closure ⟨∑ i, a i • b i, by simp [diag_qsmul, basis_apply, Pi.map]⟩
  intro x
  simpa using h ((basis r b).repr x)
