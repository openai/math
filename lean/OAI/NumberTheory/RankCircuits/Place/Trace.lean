module

public import OAI.NumberTheory.RankCircuits.Place.Weak
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

abbrev Index (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Determinant of the pairing between integral basis and any test tuple. -/
lemma cross (y : Index K → K) :
    (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)).det =
      discr K * ((integralBasis K).toMatrix y).det := by
  rw [coe_discr, Algebra.discr, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply, Basis.toMatrix_apply]
  conv => lhs; rw [← (integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma coord_int_le (p : Nat.Primes) (x : 𝓞 K) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  change ‖((integralBasis K).repr (algebraMap _ _ x) i : Cp p)‖ ≤ 1
  rw [integralBasis_repr_apply, eq_intCast, Rat.cast_intCast]
  exact cp_norm_int_le_one ..


lemma coord_le {x : K} (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) (i : Index K) :
    ‖((integralBasis K).repr x i : Cp p)‖ ≤ 1 := by
  obtain ⟨z,hz,h⟩ := clear_p _ hx
  have h' : ‖((integralBasis K).repr (z * x) i : Cp p)‖ ≤ 1 := coord_int_le p ⟨_,h⟩ i
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Rat.cast_mul,
    Rat.cast_intCast, norm_mul, hz, one_mul] at h'
  exact h'

lemma det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (h : ∀ i j, ‖(M i j : Cp p)‖ ≤ 1) : ‖(M.det : Cp p)‖ ≤ 1 := by
  let N := Matrix.of fun i j => (⟨_,h i j⟩ : cpInt p)
  change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
  rw [RingHom.map_det]
  change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
  rw [← RingHom.map_det]
  exact N.det.prop

def IsDual (p : Nat.Primes) (y : K) : Prop :=
  ∀ x : 𝓞 K, ‖(Algebra.trace ℚ K (x * y) : Cp p)‖ ≤ 1


lemma dual_norm {y : K} (h : IsDual p y) :
    ‖(discr K : Cp p)‖ * ‖(Algebra.norm ℚ y : Cp p)‖ ≤ 1 := by
  let b := integralBasis K
  let z i := y * b i
  have hm : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext; rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
  rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul, Algebra.norm_eq_matrix_det b,
    ← hm, ← cross]
  apply det_le
  intro i j
  rw [Matrix.of_apply, Algebra.traceForm_apply, show integralBasis K i * z j = b i * b j * y by
      dsimp [z,b]; ring]
  simp only [b, integralBasis_apply]
  exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)

lemma basis_dual (p : Nat.Primes) (i : Index K) :
    IsDual p ((integralBasis K).traceDual i) := by
  intro x
  rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual]
  exact coord_int_le ..

lemma discr_lb (p : Nat.Primes) (a : ℚ)
    (h : ∀ y : K, IsDual p y → ∀ v : FinEmb K p, ‖v (a • y)‖ ≤ 1) :
    ‖(a : Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K : Cp p)‖ := by
  let b := integralBasis K
  let y i := a • b.traceDual i
  have e := cross y
  have mat : (Matrix.of fun i j => Algebra.traceForm ℚ K (integralBasis K i) (y j)) = a • 1 := by
    ext
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    unfold y b
    rw [map_smul, Algebra.traceForm_apply, Basis.trace_mul_traceDual]
  rw [mat, Matrix.det_smul, Matrix.det_one, mul_one, ← finrank_eq_card_basis b] at e
  rw [← norm_pow, ← Rat.cast_pow, e, Rat.cast_mul, Rat.cast_intCast, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact det_le _ fun i j => coord_le (h _ (basis_dual p j)) i

end PadTrace

end OAI.NumberTheory.RankCircuits
