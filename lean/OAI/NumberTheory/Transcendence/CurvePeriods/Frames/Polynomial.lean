module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Spec
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Polynomial comparisons and truncated moments

1. A comparison family is closed under truncated symmetric algebras. We use the
column action on polynomial coefficients, i.e. transpose of the affine
matrix (on evaluations) associated to the transposed variable matrix.
This is a tensor quotient.

2. The ambient spaces in the tower. They are vectors of polynomial
distributions: linear combinations of point masses. We define moments
and restrict across levels.

3. Readouts by local polynomials. A support condition will permit
freezing coefficients as evaluated at one point.

We use PolyAction (coordinates, evaluation span) and Groups (tensors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith Groups PolyAction
open scoped Kronecker

/-! ## Symmetric powers -/

variable {K σ : Type} [Field K]

section
variable {n : ℕ}

/-- Multiply by a variable or include by 1. -/
def succ : Mon σ n × (σ ⊕ Unit) → Mon σ (n+1)
  | (m, .inr _) => ⟨m.val, Nat.le_succ_of_le m.le⟩
  | (m, .inl j) => ⟨m.val + Finsupp.single j 1, by simpa using m.le⟩

lemma succ_surjective : Function.Surjective (@succ σ n) := by
  rintro ⟨m,h⟩
  by_cases low : m.degree ≤ n
  · exact ⟨(⟨m, low⟩, .inr ()), rfl⟩
  obtain ⟨g, le, gd⟩ := Finsupp.exists_le_degree_eq m n (by omega)
  obtain ⟨a,rfl⟩ := exists_add_of_le le
  rw [map_add, gd] at low h
  have ha : a ∈ Set.range (fun i => Finsupp.single i 1) := by
    rw [Finsupp.range_single_one, Set.mem_ofPred_eq]; omega
  obtain ⟨i,rfl⟩ := ha
  exact ⟨(⟨g,gd.le⟩, .inl i), rfl⟩

variable [Fintype σ] [DecidableEq σ]

variable (σ K) in
/-- Multiplication matrix. -/
def multiply (n : ℕ) : Matrix (Mon σ (n+1)) (Mon σ n × (σ ⊕ Unit)) K :=
  (1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K).submatrix id succ

lemma multiply_surjective (n : ℕ) : Function.Surjective (multiply K σ n).mulVec := by
  choose t ht using @succ_surjective σ n
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨of (fun i j => if i = t j then 1 else 0), ?_⟩
  ext i j
  simp [mul_apply, multiply]
  exact congrArg ((1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) i) (ht j)

lemma multiply_eval (x : σ → K) (n : ℕ) :
    (multiply K σ n)ᵀ *ᵥ evalVec (n+1) x =
      vecTensor (evalVec n x) (Sum.elim x 1) := by
  rw [multiply, transpose_submatrix, transpose_one]
  change ((1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) *ᵥ evalVec (n+1) x) ∘ succ = _
  rw [one_mulVec]
  funext ⟨m, j⟩
  cases j <;> simp [succ, evalVec_eq, monoEval_add, vecTensor_apply]

lemma multiply_intertwine [Infinite K] (A : Matrix σ σ K) (n : ℕ) :
    multiply K σ n *
      ((affMat n Aᵀ 0)ᵀ ⊗ₖ fromBlocks A 0 0 (1 : Matrix Unit Unit K)) =
    (affMat (n+1) Aᵀ 0)ᵀ * multiply K σ n := by
  apply transpose_injective
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec _)
  intro x
  simp only [transpose_mul, transpose_transpose, ← kroneckerMap_transpose, fromBlocks_transpose,
    transpose_zero, transpose_one, toLin'_apply, ← mulVec_mulVec, multiply_eval,
    affMat_mulVec_evalVec_linear, kronecker_mulVec_vecTensor, fromBlocks_mulVec,
    zero_mulVec, one_mulVec, zero_add, add_zero]
  rfl

end

section
variable [Fintype σ] [DecidableEq σ]

lemma unit_affMat {A : Matrix σ σ K} (h : IsUnit A) (n : ℕ) :
    IsUnit (affMat n A 0) :=
  (AGL.sym n ⟨h.unit, 0⟩).isUnit

/-- Comparison for polynomials. -/
def poly (c : Comparison K σ) (n : ℕ) : Comparison K (Mon σ n) :=
  .ofUnit (fun v => (affMat n (c.mat v)ᵀ 0)ᵀ) (fun v =>
    (isUnit_transpose _).mpr (unit_affMat ((isUnit_transpose _).mpr (c.unit v)) _))

lemma poly_here [NumberField K] (i : RootI K) (c : Comparison K σ) (v : Place K)
    (n : ℕ) :
    ((poly c n).here i v)ᵀ = affMat n (c.here i v)ᵀ 0 := by
  cases v with
  | fin _ => simp [Comparison.here_fin]
  | inf v =>
    rw [Comparison.here_inf, Comparison.here_inf, poly, Comparison.mat_ofUnit,
      transpose_map, transpose_transpose]
    exact map_affMat_linear _ _ (i.equiv v).symm.toRingHom

lemma poly_zero (c : Comparison K σ) : poly c 0 = 1 := by
  apply Comparison.ext
  intro v
  rw [poly, Comparison.mat_ofUnit, Comparison.mat_one]
  apply transpose_injective
  rw [transpose_transpose, transpose_one]
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec 0)
  intro x
  rw [toLin'_apply, affMat_mulVec_evalVec_linear, toLin'_apply, one_mulVec]
  funext m
  have h : m = 0 := Mon.ext ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero m.le))
  simp [h]

def poly_succ (c : Comparison K σ) (n : ℕ) :
    Projection ((poly c n).prod (c.sum (1 : Comparison K Unit))) (poly c (n+1)) where
  mat := multiply ℚ σ n
  surjective := multiply_surjective n
  intertwine v := by
    have e : (multiply ℚ σ n).map (algebraMap ℚ ℂ) = multiply ℂ σ n := by
      rw [multiply, ← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    rw [e, Comparison.mat_prod, Comparison.mat_sum, Comparison.mat_one]
    exact multiply_intertwine _ _

lemma poly_mem {A : CmpFamily K} {c : Comparison K σ} (hc : A.mem c) (n : ℕ) :
    A.mem (poly c n) := by
  induction n with
  | zero => rw [poly_zero]; exact A.one
  | succ n ih => exact A.quot (poly_succ _ _) (A.prod ih (A.sum hc A.one))

end

/-! ## Distribution coordinates -/

open MvPolynomial

variable {d L : Type}

abbrev Dist (d σ : Type) (n : ℕ) (K : Type) := d × Mon σ n → K

namespace Dist

/-- Pure mass at z. -/
def atom (n : ℕ) (z : σ → K) : (d → K) →ₗ[K] Dist d σ n K :=
  vecTensor.flip (evalVec n z)

lemma atom_apply (n : ℕ) (z : σ → K) (a : d → K) :
    atom n z a = vecTensor a (evalVec n z) := rfl

variable [Finite σ] {n : ℕ}

lemma ext_atom [Infinite K] [Finite d] {V : Type} [AddCommGroup V] [Module K V]
    {f g : Dist d σ n K →ₗ[K] V}
    (h : ∀ z a, f (atom n z a) = g (atom n z a)) :
    f = g := by
  apply LinearMap.ext
  intro y
  induction y using vecTensor_induction with
  | tmul a v =>
    have eq : f.comp (vecTensor a) = g.comp (vecTensor a) :=
      LinearMap.ext_on_range (span_evalVec n) (fun z => h z a)
    exact DFunLike.congr_fun eq v
  | add => simp [*]

variable [Field L] [Algebra K L]

variable (K n) in
/-- Read out one polynomial against one component. -/
def obs (i : d) : MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ m, (LinearMap.proj m ∘ₗ coeffVec n).smulRight
    (Algebra.linearMap K L ∘ₗ LinearMap.proj (i,m))

lemma obs_apply (i : d) (p : MvPolynomial σ L) (y : Dist d σ n K) :
    obs K n i p y = ∑ m, coeffVec n p m * algebraMap K L (y (i,m)) := by
  simp [obs, LinearMap.sum_apply]

lemma obs_atom (i : d) {p : MvPolynomial σ L} (hp : p.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    obs K n i p (atom n z a) =
      eval (algebraMap K L ∘ z) p * algebraMap K L (a i) := by
  rw [obs_apply, ← coeffVec_dotProduct _ hp, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [atom_apply, vecTensor_apply, map_mul, map_evalVec, mul_assoc, mul_comm _ (algebraMap K L _)]
  rfl

/-- Base field moments. -/
def moment (n : ℕ) :
    MvPolynomial σ K →ₗ[K] Dist d σ n K →ₗ[K] d → K where
  toFun p := LinearMap.pi (fun i => obs K n i p)
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp

lemma moment_apply (p : MvPolynomial σ K) (y : Dist d σ n K) (i : d) :
    moment n p y i = obs K n i p y := rfl

lemma moment_atom {p : MvPolynomial σ K} (hp : p.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    moment n p (atom n z a) = eval z p • a :=
  funext (fun i => obs_atom i hp z a)

lemma obs_map (i : d) (p : MvPolynomial σ K) (y : Dist d σ n K) :
    obs K n i (p.map (algebraMap K L)) y = algebraMap K L (moment n p y i) := by
  simp [moment_apply, obs_apply, coeffVec_map]

end Dist

/-! ## Utilities: monomials -/

section
variable {n : ℕ}

/-- Monomial. -/
def mono (m : Mon σ n) : MvPolynomial σ K := monomial m.val 1

lemma degree_mono (m : Mon σ n) : (mono (K := K) m).totalDegree ≤ n :=
  (totalDegree_monomial_le _ _).trans m.le

lemma eval_mono (z : σ → K) (m : Mon σ n) :
    eval z (mono m) = evalVec n z m := by
  rw [mono, eval_monomial, one_mul]
  rfl

lemma map_mono [Field L] (f : K →+* L) (m : Mon σ n) :
    MvPolynomial.map f (mono m) = mono m := by
  rw [mono, map_monomial, map_one, mono]

variable [Finite σ]

lemma sum_mono {p : MvPolynomial σ K} (hp : p.totalDegree ≤ n) :
    ∑ m, coeffVec n p m • mono m = p := by
  refine Eq.trans ?_ (fromCoeffs_coeffVec hp)
  rw [fromCoeffs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mono, ← map_smul, smul_eq_mul, mul_one]

lemma mem_of_mono (S : Submodule K (MvPolynomial σ K))
    (h : ∀ m : Mon σ n, mono m ∈ S)
    {p} (hp : p.totalDegree ≤ n) : p ∈ S := by
  rw [← sum_mono hp]
  exact Submodule.sum_mem _ (fun m _ => S.smul_mem _ (h m))

end

namespace Dist

variable [Finite σ] [Field L] [Algebra K L]
  {n n' : ℕ}

lemma obs_mono (i : d) (m : Mon σ n) (y : Dist d σ n K) :
    obs K n i (mono m) y = algebraMap K L (y (i,m)) := by
  classical
  simp [obs_apply, mono, coeffVec_apply, coeff_monomial, Mon.val_injective.eq_iff]

/-- Dual to multiplication by r (then truncating above degree n'). -/
def shift (n n' : ℕ) (r : MvPolynomial σ K) :
    Dist d σ n' K →ₗ[K] Dist d σ n K :=
  LinearMap.pi (fun u => obs K n' u.1 (mono u.2 * r))

variable {r : MvPolynomial σ K}

lemma shift_atom (deg : n + r.totalDegree ≤ n')
    (z : σ → K) (a : d → K) :
    shift n n' r (atom n' z a) = atom n z (eval z r • a) := by
  funext ⟨i,m⟩
  change moment n' (mono m * r) (atom n' z a) i = _
  rw [moment_atom ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_right (degree_mono m) _).trans deg)), atom_apply,
    map_mul, eval_mono, vecTensor_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_comm]

lemma obs_shift (i : d) {q : MvPolynomial σ L} (hq : q.totalDegree ≤ n)
    (r : MvPolynomial σ K) (y : Dist d σ n' K) :
    obs K n i q (shift n n' r y) =
      obs K n' i (q * r.map (algebraMap K L)) y := by
  rw [← sum_mono hq]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [obs_mono, ← map_mono (algebraMap K L), ← map_mul, obs_map]
  rfl

lemma moment_shift {q : MvPolynomial σ K} (hq : q.totalDegree ≤ n)
    (r : MvPolynomial σ K) (y : Dist d σ n' K) :
    moment n q (shift n n' r y) = moment n' (q * r) y := by
  funext i
  rw [moment_apply, moment_apply, obs_shift i hq, Algebra.algebraMap_self, MvPolynomial.map_id]

lemma freeze {b : ℕ} {x : σ → K} {p : MvPolynomial σ K} {y : Dist d σ n K}
    (h : ∀ q : MvPolynomial σ K, q.totalDegree ≤ b → eval x q = 0 →
      moment n (p * q) y = 0) :
    shift b n p y = atom b x (moment n p y) := by
  funext ⟨i,m⟩
  let q : MvPolynomial σ K := mono m
  have deg : q.totalDegree ≤ b := degree_mono m
  have van := h (q - C (eval x q))
    ((totalDegree_sub _ _).trans (max_le deg (by simp))) (by simp)
  rw [mul_comm, sub_mul, ← smul_eq_C_mul, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, sub_eq_zero] at van
  change moment n (q * p) y i = _
  rw [van, atom_apply, vecTensor_apply, Pi.smul_apply, smul_eq_mul,
    show eval x q = evalVec b x m from eval_mono x m, mul_comm]

end Dist

/-! ## Readouts in testing systems

Apply T to variables, specialize polynomial coefficients from K,
and use as tests all low-degree multiples of the resulting polynomial
rows. Here we develop the encoding-independent API for this construction.
-/

namespace Dist

variable [Fintype σ] [Field L] [Algebra K L]
  (T : Matrix σ σ L)

/-- Evaluate in variables transformed by T. -/
def move : MvPolynomial σ K →+* MvPolynomial σ L :=
  (bind₁ (affine T 0)).toRingHom.comp (MvPolynomial.map (algebraMap K L))

lemma move_apply (p : MvPolynomial σ K) :
    move T p = bind₁ (affine T 0) (p.map (algebraMap K L)) := rfl

lemma deg_ex {p : MvPolynomial σ K} {n} (h : p.totalDegree ≤ n) :
    (p.map (algebraMap K L)).totalDegree ≤ n := by
  rw [← fromCoeffs_coeffVec h, map_fromCoeffs]
  exact totalDegree_fromCoeffs _

lemma deg_move {p : MvPolynomial σ K} {n} (h : p.totalDegree ≤ n) :
    (move T p).totalDegree ≤ n :=
  (totalDegree_bind₁_affine_le ..).trans (deg_ex h)

lemma eval_move (p : MvPolynomial σ K) (z : σ → L) :
    eval z (move T p) = aeval (T *ᵥ z) p := by
  have e : (fun i => eval₂Hom (.id L) z (affine T 0 i)) = T *ᵥ z :=
    funext fun i => (eval_affine T 0 z i).trans (by rw [add_zero])
  rw [move_apply, eval, eval₂Hom_bind₁, e, aeval_def]
  exact eval_map ..

variable (K) in
lemma mem_of_move [DecidableEq σ] (u : IsUnit T)
    (S : Submodule L (MvPolynomial σ L))
    {n : ℕ}
    (h : ∀ m : Mon σ n, move T (mono (K := K) m) ∈ S) {p} (hp : p.totalDegree ≤ n) :
    p ∈ S := by
  obtain ⟨T, rfl⟩ := u
  have ht (m : Mon σ n) :
      mono m ∈ S.comap (bind₁ (affine T.val 0)).toLinearMap := by
    simpa only [move_apply, map_mono, Submodule.mem_comap, AlgHom.toLinearMap_apply]
      using h m
  have hq := mem_of_mono _ ht
    ((totalDegree_bind₁_affine_le T⁻¹.val 0 p).trans hp)
  rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply, bind₁_affine_comp,
    Units.inv_mul, mulVec_zero, add_zero, affine_one, bind₁_X_left,
    AlgHom.id_apply] at hq

variable [Fintype d] (P : d → MvPolynomial σ K)

/-- Polynomial row-series indexed by a multiplier. -/
def series (n : ℕ) : MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ i, obs K n i ∘ₗ LinearMap.mulLeft L (move T (P i))

variable {n : ℕ}

lemma series_apply (q) (y : Dist d σ n K) :
    series T P n q y =
      ∑ i, obs K n i (move T (P i) * q) y := by
  simp only [series, LinearMap.sum_apply]
  rfl

lemma series_atom (q : MvPolynomial σ L)
    (deg : ∀ i, (P i).totalDegree + q.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    series T P n q (atom n z a) =
      eval (algebraMap K L ∘ z) q *
        ∑ i, aeval (T *ᵥ (algebraMap K L ∘ z)) (P i) *
          algebraMap K L (a i) := by
  rw [series_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_atom, map_mul, eval_move, ← mul_assoc, mul_comm (aeval _ _)]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))

lemma series_shift (q : MvPolynomial σ L)
    (deg : ∀ i, (P i).totalDegree + q.totalDegree ≤ n)
    (n' : ℕ) (r : MvPolynomial σ K) :
    (series T P n q).comp (shift n n' r) =
      series T P n' (q * r.map (algebraMap K L)) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, series_apply, series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_shift, mul_assoc]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))

variable [DecidableEq d]

variable (d) in
/-- Full transposed comparison. -/
def block (n : ℕ) : Matrix (d × Mon σ n) (d × Mon σ n) L :=
  (1 : Matrix d d L) ⊗ₖ affMat n T 0

lemma unit_block [DecidableEq σ] (h : IsUnit T) :
    IsUnit (block d T n) :=
  Matrix.IsUnit.kronecker isUnit_one (unit_affMat h _)

/-- Series matches rows in a Betti framing. -/
lemma row_series {J : Type} [Finite J] (w : J → ℝ) (R : Matrix J (d × Mon σ n) K)
    (j : J) (p : MvPolynomial σ K)
    (deg : ∀ i, (P i * p).totalDegree ≤ n)
    (e : ∀ i m, R j (i,m) = coeffVec n (P i * p) m) :
    (Tests.ofMatrix K (R.map (algebraMap K L) * block d T n) w).row j =
      series T P n (move T p) := by
  apply LinearMap.ext
  intro y
  rw [Tests.ofMatrix_apply, mulVec, dotProduct, Fintype.sum_prod_type, series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  rw [← map_mul, move_apply, coeffVec_bind₁_affine _ _ (deg_ex (deg i)), coeffVec_map]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, block, map_apply,
    kroneckerMap_apply, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e]
  rfl

end Dist
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
