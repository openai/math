module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Spectral lemmas for F

Multiplicity bounds that generate a rank gap. Polynomial slot calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Module Polynomial

variable {K L r : Type*} [Field K] [Field L] [DecidableEq r] [Fintype r]

lemma rank_shift_gen (A : Matrix r r K) (α : K) (n : ℕ) :
    ((A - α • 1) ^ n).rank + finrank K ↥(End.genEigenspace (toLin' A) α n) =
      Fintype.card r := by
  rw [End.genEigenspace_nat]
  let U := (A - α • 1) ^ n
  have he : toLin' U = (toLin' A - α • 1) ^ n := by
    change toLinAlgEquiv' _ = (toLinAlgEquiv' _ - α • 1) ^ _
    simp only [U, map_pow, map_sub, map_smul, map_one]
  rw [← he, ← finrank_pi K]
  exact (toLin' U).finrank_range_add_finrank_ker

lemma rank_shift (A : Matrix r r K) (α : K) :
    ((A - α • 1) ^ Fintype.card r).rank + A.charpoly.rootMultiplicity α =
      Fintype.card r := by
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    End.maxGenEigenspace_eq_genEigenspace_finrank, finrank_pi]
  exact rank_shift_gen ..

lemma le_rank_shift (A : Matrix r r K) (α : K) (n : ℕ) :
    Fintype.card r ≤ ((A - α • 1) ^ n).rank + A.charpoly.rootMultiplicity α := by
  rw [← charpoly_toLin', ← rank_shift_gen A α n]
  exact Nat.add_le_add_left (LinearMap.finrank_genEigenspace_le ..) _

lemma le_rank_pow_split (A : Matrix r r K) (n m : ℕ)
    {h : K[X]} (hm : h.Monic) (hs : h.Splits)
    (hmul : ∀ β, h.IsRoot β → A.charpoly.rootMultiplicity β ≤ m) :
    Fintype.card r ≤ (aeval A (h ^ n)).rank + h.natDegree * m := by
  have hc : ∀ β ∈ h.roots, A.charpoly.rootMultiplicity β ≤ m := fun _ hb =>
    hmul _ (isRoot_of_mem_roots hb)
  rw [hs.natDegree_eq_card_roots]
  nth_rw 1 [hs.eq_prod_roots_of_monic hm]
  generalize h.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, map_mul, Multiset.card_cons, add_mul,
      map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    let R := aeval A ((s.map fun x => X - C x).prod ^ n)
    let B := (A - β • 1) ^ n
    change _ ≤ (B * R).rank + _
    have hsyl := rank_add_rank_le_rank_mul_add_card B R
    have hb : Fintype.card r ≤ B.rank + m := (le_rank_shift A β n).trans
      (Nat.add_le_add_left (hc β (by simp)) _)
    have ih : Fintype.card r ≤ R.rank + s.card * m := ih fun x hx => hc _ (by simp [hx])
    omega

lemma matrix_map_aeval (j : K →+* L) (A : Matrix r r K) (g : K[X]) :
    (aeval A g).map j = aeval (A.map j) (g.map j) := by
  let := j.toAlgebra
  change _ = aeval _ (g.map (algebraMap K L))
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply (Algebra.ofId K L).mapMatrix A g).symm

lemma multiplicity_factor (j : K →+* L) {h g : K[X]} (hs : h.Separable)
    (hc : IsCoprime h g) (n : ℕ) (β : L) (hb : (h.map j).IsRoot β) :
    ((h ^ n * g).map j).rootMultiplicity β = n := by
  have hg : ¬ (g.map j).IsRoot β := by
    intro hb'
    obtain ⟨a,b,e⟩ := hc.map (Polynomial.mapRingHom j)
    change a * h.map j + b * g.map j = 1 at e
    apply zero_ne_one' L
    simpa [hb.eq_zero, hb'.eq_zero] using congrArg (eval β) e
  have hs' : (h.map j).Separable := hs.map
  have hm : (h.map j).rootMultiplicity β = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs' β)
      ((rootMultiplicity_pos hs'.ne_zero).mpr hb)
  have hg0 : g.map j ≠ 0 := by intro e; exact hg (by rw [e]; simp)
  rw [Polynomial.map_mul, Polynomial.map_pow]
  induction n with
  | zero => simpa using rootMultiplicity_eq_zero hg
  | succ n ih =>
    rw [pow_succ', mul_assoc, rootMultiplicity_mul, ih, hm, add_comm]
    exact mul_ne_zero hs'.ne_zero (mul_ne_zero (pow_ne_zero _ hs'.ne_zero) hg0)

/-- The local auxiliary polynomial: evaluate it on the matrix to project
into a space of dimension bounded by multiplicity times local degree. -/
lemma exists_factor_rank [CharZero K] [Algebra K L] [IsAlgClosed L]
    (A : Matrix r r K) {α : L} (ha : IsIntegral K α) :
    ∃ g : K[X], g.natDegree ≤ Fintype.card r ∧ aeval α g ≠ 0 ∧
      (aeval A g).rank ≤ (minpoly K α).natDegree *
        ((A.map (algebraMap K L)).charpoly.rootMultiplicity α) := by
  let h := minpoly K α
  have hm : h.Monic := minpoly.monic ha
  have hi : Irreducible h := minpoly.irreducible ha
  let n := multiplicity h A.charpoly
  obtain ⟨g, hg, hnd⟩ :=
    (finiteMultiplicity_of_degree_pos_of_monic (minpoly.degree_pos ha) hm
      A.charpoly_monic.ne_zero).exists_eq_pow_mul_and_not_dvd
  change A.charpoly = h ^ n * g at hg
  refine ⟨g, ?_, fun e => hnd (minpoly.dvd _ _ e), ?_⟩
  · rw [← charpoly_natDegree_eq_dim A]
    exact natDegree_le_of_dvd (by rw [hg]; exact dvd_mul_left ..) A.charpoly_monic.ne_zero
  let j := algebraMap K L
  have hmultip (β) (hb : (h.map j).IsRoot β) :
      (A.map j).charpoly.rootMultiplicity β = n := by
    rw [charpoly_map, hg]
    exact multiplicity_factor j hi.separable (hi.coprime_iff_not_dvd.mpr hnd) _ β hb
  have he : (h.map j).IsRoot α := by
    rw [IsRoot.def, eval_map_algebraMap]
    exact minpoly.aeval ..
  rw [hmultip _ he]
  have hr := le_rank_pow_split (A.map j) n n (hm.map j) (IsAlgClosed.splits _)
    fun β hb => (hmultip β hb).le
  rw [← Polynomial.map_pow, ← matrix_map_aeval, rank_map, natDegree_map] at hr
  have hs := rank_add_rank_le_rank_mul_add_card (aeval A (h ^ n)) (aeval A g)
  rw [← map_mul, ← hg, aeval_self_charpoly, rank_zero] at hs
  change _ ≤ h.natDegree * n
  omega

lemma root_mul_root [IsAlgClosed K] {A B : Matrix r r K} (hc : Commute A B)
    {μ : K} (hm : (A * B).charpoly.IsRoot μ) :
    ∃ α β, A.charpoly.IsRoot α ∧ B.charpoly.IsRoot β ∧ α * β = μ := by
  simp only [← charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly] at hm ⊢
  let U := End.eigenspace (toLin' (A * B)) μ
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hm
  have hs : ∀ x ∈ U, toLin' B x ∈ U := by
    intro x hx
    unfold U
    rw [End.mem_eigenspace_iff,
      ← map_smul, ← End.mem_eigenspace_iff.mp hx, ← toLin'_mul_apply,
      ← toLin'_mul_apply, (hc.mul_left (Commute.refl _)).eq]
  obtain ⟨β,hb⟩ := End.exists_eigenvalue ((toLin' B).restrict hs)
  obtain ⟨⟨x,hx⟩,he,h0⟩ := hb.exists_hasEigenvector
  have hxB : toLin' B x = β • x :=
    congrArg Subtype.val (End.mem_eigenspace_iff.mp he)
  have hx0 : x ≠ 0 := fun e => h0 (Subtype.ext e)
  have hxAB : β • toLin' A x = μ • x := by
    rw [← map_smul, ← hxB, ← toLin'_mul_apply]
    exact End.mem_eigenspace_iff.mp hx
  have hb' : End.HasEigenvalue (toLin' B) β :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hxB, hx0⟩
  by_cases hz : β = 0
  · have : Nontrivial (r → K) := ⟨⟨_, _, hx0⟩⟩
    obtain ⟨α,ha⟩ := End.exists_eigenvalue (toLin' A)
    refine ⟨α,β,ha,hb',?_⟩
    rw [hz, zero_smul] at hxAB
    rw [hz, mul_zero, (smul_eq_zero.mp hxAB.symm).resolve_right hx0]
  refine ⟨μ / β, β, End.hasEigenvalue_of_hasEigenvector
    ⟨End.mem_eigenspace_iff.mpr ?_, hx0⟩, hb', div_mul_cancel₀ _ hz⟩
  rw [div_eq_inv_mul, mul_smul, ← hxAB, inv_smul_smul₀ hz]

open IntermediateField in
lemma degree_mul [Algebra K L] {x y : L} (hx : IsIntegral K x) (hy : IsIntegral K y) :
    (minpoly K (x * y)).natDegree ≤ (minpoly K x).natDegree * (minpoly K y).natDegree := by
  rw [← adjoin.finrank (hx.mul hy), ← adjoin.finrank hx, ← adjoin.finrank hy]
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  have h : K⟮x * y⟯ ≤ K⟮x⟯ ⊔ K⟮y⟯ := by
    rw [adjoin_simple_le_iff]
    exact mul_mem (adjoin_simple_le_iff.mp le_sup_left)
      (adjoin_simple_le_iff.mp le_sup_right)
  exact le_trans
    (LinearMap.finrank_le_finrank_of_injective (f := (inclusion h).toLinearMap) (inclusion h).injective)
    (finrank_sup_le ..)

lemma degree_top (B : Type*) [Field B] [Algebra K B] [Algebra K L]
    [Algebra B L] [IsScalarTower K B L] {x : L} (hx : IsIntegral K x) :
    (minpoly B x).natDegree ≤ (minpoly K x).natDegree := by
  rw [← natDegree_map (f := algebraMap K B)]
  refine natDegree_le_of_dvd (minpoly.dvd B x ?_) ((minpoly.monic hx).map _).ne_zero
  rw [aeval_map_algebraMap, minpoly.aeval]

lemma degree_root_matrix [Algebra K L] (A : Matrix r r K) {α : L}
    (h : (A.map (algebraMap K L)).charpoly.IsRoot α) :
    IsIntegral K α ∧ (minpoly K α).natDegree ≤ Fintype.card r := by
  rw [charpoly_map, IsRoot.def, eval_map_algebraMap] at h
  refine ⟨⟨_, A.charpoly_monic, h⟩, ?_⟩
  rw [← charpoly_natDegree_eq_dim A]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ h) A.charpoly_monic.ne_zero

lemma charpoly_eq_of_mult [IsAlgClosed K] (A B : Matrix r r K)
    (h : ∀ α, A.charpoly.IsRoot α →
      A.charpoly.rootMultiplicity α ≤ B.charpoly.rootMultiplicity α) :
    A.charpoly = B.charpoly := by
  classical
  have ha := IsAlgClosed.splits A.charpoly
  have hb := IsAlgClosed.splits B.charpoly
  have he : A.charpoly.roots = B.charpoly.roots := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_count]
      intro α
      rw [count_roots, count_roots]
      by_cases hr : A.charpoly.IsRoot α
      · exact h α hr
      rw [rootMultiplicity_eq_zero hr]; exact Nat.zero_le _
    · rw [← ha.natDegree_eq_card_roots, ← hb.natDegree_eq_card_roots,
        charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim]
  rw [ha.eq_prod_roots_of_monic A.charpoly_monic, he,
    ← hb.eq_prod_roots_of_monic B.charpoly_monic]

/-! ## Slot polynomials

We use `T × Fin s → K` as the measurement space consisting of `s`
copies of `T → K`. A point in it is interpreted as a polynomial of
degree less than `s`. We develop the coordinate change around a scalar
`α` and the Taylor formula at a matrix, as needed for spectral
projections. -/

variable {T : Type*} {s : ℕ}

/-- The coordinate in slot `i`. -/
def lane (i : Fin s) : (T × Fin s → K) →ₗ[K] (T → K) :=
  LinearMap.funLeft K K (fun t => (t, i))

lemma lane_ext {x y : T × Fin s → K} (h : ∀ i, lane i x = lane i y) : x = y :=
  funext fun (t,i) => congrFun (h i) t

/-- A scalar polynomial times a fixed vector. -/
def parcel (s : ℕ) (p : K[X]) : (T → K) →ₗ[K] (T × Fin s → K) where
  toFun v ti := p.coeff ti.2.val * v ti.1
  map_add' x y := by ext; exact mul_add ..
  map_smul' c x := by ext; exact mul_left_comm ..

lemma lane_parcel (p : K[X]) (v : T → K) (i : Fin s) :
    lane i (parcel s p v) = p.coeff i.val • v := rfl

lemma map_parcel (j : K →+* L) (p : K[X]) (v : T → K) :
    j ∘ parcel s p v = parcel s (p.map j) (j ∘ v) := by
  ext
  change j (_ * _) = (_ : L[X]).coeff _ * j _
  rw [coeff_map, map_mul]

def trow (α : K) (j : ℕ) : (T × Fin s → K) →ₗ[K] T → K :=
  ∑ i : Fin s, (taylor α (X ^ i.val)).coeff j • lane i

lemma trow_apply (α : K) (j : ℕ) (x : T × Fin s → K) :
    trow α j x = ∑ i : Fin s, (taylor α (X ^ i.val)).coeff j • lane i x := by
  simp [trow, LinearMap.sum_apply]

lemma trow_parcel (α : K) (j : ℕ) {p : K[X]} (hp : p.natDegree < s) (v : T → K) :
    trow α j (parcel s p v) = (taylor α p).coeff j • v := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  rw [trow_apply, map_sum, ← Fin.sum_univ_eq_sum_range, finsetSum_coeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lane_parcel, taylor_mul, taylor_C, coeff_C_mul, smul_smul, mul_comm]

lemma map_trow (κ : K →+* L) (α : K) (j : ℕ) (x : T × Fin s → K) :
    κ ∘ trow α j x = trow (κ α) j (κ ∘ x) := by
  ext
  simp only [Function.comp_apply, trow_apply, Finset.sum_apply, map_sum, Pi.smul_apply,
    smul_eq_mul, _root_.map_mul, ← coeff_map, map_taylor, Polynomial.map_pow, Polynomial.map_X]
  rfl

/-- Truncated Taylor expansion in the small system. -/
def thead [Fintype T] (α : K) (H : Matrix r T K) (n : ℕ) :
    (T × Fin s → K) →ₗ[K] r × Fin n → K :=
  LinearMap.pi fun (i,j) => LinearMap.proj i ∘ₗ H.mulVecLin ∘ₗ trow α j.val

omit [Fintype r] [DecidableEq r] in
lemma lane_thead [Fintype T] (α : K) (H : Matrix r T K) {n : ℕ}
    (x : T × Fin s → K) (i : Fin n) :
    lane i (thead α H n x) = H *ᵥ trow α i.val x := rfl

def centered (α : K) (i : Fin s) : (T → K) →ₗ[K] T × Fin s → K :=
  parcel s ((X - C α) ^ i.val)

lemma trow_centered (α : K) (i j : Fin s) (v : T → K) :
    trow α i.val (centered α j v) = if i = j then v else 0 := by
  rw [centered, trow_parcel α _ (by simp), taylor_pow]
  simp [coeff_X_pow, Fin.ext_iff]

lemma trow_centered_sum (α : K) (v : Fin s → T → K) (i : Fin s) :
    trow α i.val (∑ j, centered α j (v j)) = v i := by
  simp [trow_centered]

omit [Fintype r] [DecidableEq r] in
lemma surjective_thead [Fintype T] (α : K) {H : Matrix r T K} (hh : Function.Surjective H.mulVec)
    {n : ℕ} (hn : n ≤ s) :
    Function.Surjective (thead (s := s) α H n) := by
  intro y
  choose v hv using fun i : Fin n => hh (lane i y)
  let w (i : Fin s) := if h : i.val < n then v ⟨i.val,h⟩ else 0
  refine ⟨∑ i, centered α i (w i), lane_ext fun i => ?_⟩
  rw [lane_thead, ← Fin.val_castLE hn, trow_centered_sum α w (i.castLE hn)]
  simpa [w] using hv i

lemma centered_sum_trow [Fintype T] (α : K) (x : T × Fin s → K) :
    ∑ j : Fin s, centered α j (trow α j.val x) = x := by
  classical
  have hs := surjective_thead α (H := (1 : Matrix T T K))
    (fun y => ⟨y, one_mulVec y⟩) (le_refl s)
  apply LinearMap.injective_iff_surjective.mpr hs
  apply lane_ext
  intro i
  rw [lane_thead, lane_thead, trow_centered_sum]

variable [Fintype T]

omit [Fintype r] [DecidableEq r] in
lemma comp_mv (κ : K →+* L) (M : Matrix r T K) (x : T → K) :
    κ ∘ (M *ᵥ x) = M.map κ *ᵥ (κ ∘ x) :=
  funext fun _ => κ.map_mulVec ..

omit [Fintype r] [DecidableEq r] in
lemma map_thead (κ : K →+* L) (α : K) (H : Matrix r T K) (n : ℕ) (x : T × Fin s → K) :
    κ ∘ thead α H n x = thead (κ α) (H.map κ) n (κ ∘ x) := by
  apply lane_ext
  intro i
  change κ ∘ lane i (thead α H n x) = _
  rw [lane_thead, lane_thead, comp_mv, map_trow]

/-- Evaluate the polynomial `H x` at a matrix `A`. -/
def laneEval (A : Matrix r r K) (H : Matrix r T K) :
    (T × Fin s → K) →ₗ[K] r → K :=
  ∑ i : Fin s, (A ^ i.val).mulVecLin ∘ₗ H.mulVecLin ∘ₗ lane i

lemma laneEval_apply (A : Matrix r r K) (H : Matrix r T K) (x : T × Fin s → K) :
    laneEval A H x = ∑ i : Fin s, (A ^ i.val) *ᵥ H *ᵥ lane i x := by
  simp [laneEval, LinearMap.sum_apply]

lemma laneEval_parcel (A : Matrix r r K) (H : Matrix r T K)
    {p : K[X]} (hp : p.natDegree < s) (v : T → K) :
    laneEval A H (parcel s p v) = aeval A p *ᵥ H *ᵥ v := by
  rw [laneEval_apply, aeval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range, sum_mulVec]
  simp only [lane_parcel, mulVec_smul, smul_mulVec]

lemma laneEval_centered (A : Matrix r r K) (H : Matrix r T K) (α : K)
    (i : Fin s) (v : T → K) :
    laneEval A H (centered α i v) = ((A - α • 1) ^ i.val) *ᵥ H *ᵥ v := by
  rw [centered, laneEval_parcel _ _ (by simp), map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]

/-- Collapse: vanishing Taylor coefficients cost eigenvalue multiplicity. -/
lemma laneEval_mem_range (A : Matrix r r K) (H : Matrix r T K) (α : K)
    (n : ℕ) (x : T × Fin s → K) (hz : thead α H n x = 0) :
    laneEval A H x ∈ ((A - α • 1) ^ n).mulVecLin.range := by
  rw [← centered_sum_trow α x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [laneEval_centered]
  by_cases hi : i.val < n
  · have he : H *ᵥ trow α i.val x = 0 := congrArg (lane (⟨i.val,hi⟩ : Fin n)) hz
    rw [he, mulVec_zero]; exact Submodule.zero_mem _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
  rw [hj, pow_add, ← mulVec_mulVec]
  exact ⟨_, rfl⟩

lemma map_laneEval (κ : K →+* L) (A : Matrix r r K) (H : Matrix r T K)
    (x : T × Fin s → K) :
    κ ∘ laneEval A H x = laneEval (A.map κ) (H.map κ) (κ ∘ x) := by
  rw [laneEval_apply, laneEval_apply]
  ext
  rw [Function.comp_apply, Finset.sum_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Function.comp_apply (f := κ), comp_mv, comp_mv, Matrix.map_pow]
  rfl

/-! ## Some linear algebra and scalar extension -/

section
variable {n m u : Type*} [Fintype n] [Fintype m] [Fintype u]

omit [Fintype m] in
lemma range_le_cols {S : Submodule K (m → K)} (A : Matrix m n K) :
    A.mulVecLin.range ≤ S ↔ ∀ j, A.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  rfl

omit [Fintype m] in
lemma col_mem_range (A : Matrix m n K) (j : n) :
    A.col j ∈ A.mulVecLin.range :=
  (range_le_cols A).mp le_rfl j

omit [Fintype m] in
lemma factor_of_range {A : Matrix m n K} {B : Matrix m u K}
    (h : A.mulVecLin.range ≤ B.mulVecLin.range) :
    ∃ C : Matrix u n K, A = B * C := by
  have : ∀ j, ∃ x, B *ᵥ x = A.col j := (range_le_cols A).mp h
  choose x hx using this
  refine ⟨of (fun i j => x j i), ?_⟩
  ext i j
  exact congrFun (hx j).symm i

lemma exists_range (S : Submodule K (m → K)) (h : finrank K S ≤ Fintype.card n) :
    ∃ A : Matrix m n K, A.mulVecLin.range = S := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank K S)) ≤ Fintype.card n by simpa using h)
  let f := LinearMap.funLeft K K e
  have hf : Function.Surjective f := e.injective.surjective_comp_right
  let g := (finBasis K S).equivFun.symm
  classical
  refine ⟨LinearMap.toMatrix' (S.subtype ∘ₗ g.toLinearMap ∘ₗ f), ?_⟩
  change LinearMap.range (toLin' _) = _
  rw [toLin'_toMatrix', LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (show Function.Surjective (g.toLinearMap ∘ₗ f) from g.surjective.comp hf)]
  simp

/-- Extend a matrix to a spanning set. -/
lemma extend_range (A : Matrix m n K) (S : Submodule K (m → K))
    (hA : A.mulVecLin.range ≤ S) (h : finrank K S ≤ A.rank + Fintype.card u) :
    ∃ B : Matrix m u K, (A.fromCols B).mulVecLin.range = S := by
  obtain ⟨S',hdis,hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hA
  obtain ⟨B,hB⟩ := exists_range S' (show finrank K S' ≤ Fintype.card u by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range S'
    rw [hsup, hdis.eq_bot, finrank_bot] at hd
    rw [rank] at h
    omega)
  exact ⟨B, by rw [range_fromCols, hB, hsup]⟩

omit [Fintype m] in
lemma map_toMatrix [DecidableEq n] (κ : K →+* L) {f : (n → K) →ₗ[K] m → K}
    {g : (n → L) →ₗ[L] m → L} (h : ∀ x, κ ∘ f x = g (κ ∘ x)) :
    (LinearMap.toMatrix' f).map κ = LinearMap.toMatrix' g := by
  ext i j
  have hs : κ ∘ (Pi.single j (1 : K)) = Pi.single j 1 := by
    ext k; simp [Pi.single_apply, apply_ite κ]
  rw [map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← hs, ← h]
  rfl

lemma finrank_range_map (κ : K →+* L) (f : (n → K) →ₗ[K] m → K)
    (g : (n → L) →ₗ[L] m → L) (h : ∀ x, κ ∘ f x = g (κ ∘ x)) :
    finrank L g.range = finrank K f.range := by
  classical
  have hm := map_toMatrix κ h
  rw [← toLin'_toMatrix' g, ← toLin'_toMatrix' f, ← hm]
  exact rank_map ..

lemma range_eq_ker_map (κ : K →+* L)
    {A : Matrix m n K} {f : (m → K) →ₗ[K] u → K}
    {g : (m → L) →ₗ[L] u → L}
    (hg : ∀ x, κ ∘ f x = g (κ ∘ x))
    (h : A.mulVecLin.range = f.ker) :
    (A.map κ).mulVecLin.range = g.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [range_le_cols]
    intro j
    rw [LinearMap.mem_ker, col_map, ← hg]
    rw [LinearMap.mem_ker.mp ((range_le_cols A).mp h.le j)]
    ext; exact map_zero _
  · change (A.map κ).rank = _
    rw [rank_map, rank, h]
    have hf := f.finrank_range_add_finrank_ker
    have hg' := g.finrank_range_add_finrank_ker
    rw [finrank_range_map κ f g hg, finrank_pi] at hg'
    rw [finrank_pi] at hf
    omega

/-- Factor `B` through an augmentation of `A` by `d` columns. -/
lemma augment_of_rank (A : Matrix m n K) (B : Matrix m u K) (d : ℕ)
    (h : (A.fromCols B).rank ≤ A.rank + d) :
    ∃ (Y : Matrix m (Fin d) K) (L : Matrix (n ⊕ Fin d) u K), B = A.fromCols Y * L := by
  obtain ⟨Y,hY⟩ := extend_range (u := Fin d) A (A.fromCols B).mulVecLin.range
    (by rw [range_fromCols]; exact le_sup_left)
    (by rw [Fintype.card_fin]; exact h)
  refine ⟨Y, factor_of_range ?_⟩
  rw [hY, range_fromCols]
  exact le_sup_right

lemma rank_fromCols_map (A : Matrix m n K) (B : Matrix m u K) (κ : K →+* L) :
    ((A.map κ).fromCols (B.map κ)).rank = (A.fromCols B).rank := by
  rw [← fromCols_map, rank_map]

omit [Fintype m] in
lemma range_eq_of_scaling (A : Matrix m n K) {c : K} (hc : c ≠ 0) :
    (c • A).mulVecLin.range = A.mulVecLin.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨c • x, ?_⟩
    simp
  · rintro ⟨x,rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    simp [hc]

lemma bound_rank_fromCols (A : Matrix m n K) (B : Matrix m u K)
    (f : (m → K) →ₗ[K] r → K) (hf : Function.Surjective f)
    (C : Matrix r r K) (μ : K)
    (ha : A.mulVecLin.range ≤ f.ker)
    (hb : B.mulVecLin.range.map f ≤ ((C - μ • 1) ^ Fintype.card r).mulVecLin.range) :
    (A.fromCols B).rank + C.charpoly.rootMultiplicity μ ≤ Fintype.card m := by
  let U := (A.fromCols B).mulVecLin.range
  change finrank K U + _ ≤ _
  rw [← f.finrank_map_add_finrank_inf_ker U]
  have hker := Submodule.finrank_mono (inf_le_right (a := U) (b := f.ker))
  have him : finrank K (U.map f) ≤ ((C - μ • 1) ^ Fintype.card r).rank := by
    apply Submodule.finrank_mono
    unfold U
    rw [range_fromCols, Submodule.map_sup]
    refine sup_le ?_ hb
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker.mp (ha hx)]
    exact Submodule.zero_mem _
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_pi, finrank_pi] at hd
  have hr := rank_shift C μ
  omega

end

/-! ## Generating polynomial parcels -/

variable {n : ℕ}

def lowCoeffs (n : ℕ) : K[X] →ₗ[K] Fin n → K :=
  LinearMap.pi fun i => lcoeff K i.val

def packed : (Fin n → K) →ₗ[K] K[X] :=
  (degreeLT K n).subtype ∘ₗ (degreeLTEquiv K n).symm.toLinearMap

lemma packed_injective : Function.Injective (packed (K := K) (n := n)) :=
  Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective

lemma packed_lowCoeffs {p : K[X]} (hp : p.natDegree < n) :
    packed (lowCoeffs n p) = p :=
  congrArg Subtype.val ((degreeLTEquiv K n).symm_apply_apply
    ⟨p, mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hp))⟩)

lemma lowCoeffs_packed (v : Fin n → K) :
    lowCoeffs n (packed v) = v :=
  (degreeLTEquiv K n).apply_symm_apply _

lemma packed_natDegree (hn : 0 < n) (v : Fin n → K) : (packed v).natDegree < n := by
  by_cases hv : packed v = 0
  · simpa [hv]
  rw [natDegree_lt_iff_degree_lt hv]
  exact mem_degreeLT.mp ((degreeLTEquiv K n).symm v).property

lemma map_packed (hn : 0 < n) (κ : K →+* L) (v : Fin n → K) :
    (packed v).map κ = packed (κ ∘ v) := by
  have hr := packed_lowCoeffs (show ((packed v).map κ).natDegree < n from
    by simpa using packed_natDegree hn v)
  rw [← hr]
  congr 1
  ext i
  change ((packed v).map κ).coeff _ = _
  rw [coeff_map]
  exact congrArg κ (congrFun (lowCoeffs_packed v) i)

lemma packed_aeval_injective [Algebra K L] {α : L} (ha : IsIntegral K α)
    (hn : n = (minpoly K α).natDegree) :
    Function.Injective (fun v : Fin n → K => aeval α (packed v)) := by
  intro x y hxy
  apply packed_injective
  rw [← sub_eq_zero, ← map_sub]
  by_contra h
  have hd : minpoly K α ∣ packed (x-y) := minpoly.dvd _ _ (by
    rw [map_sub, map_sub, sub_eq_zero]; exact hxy)
  have := natDegree_le_of_dvd hd h
  rw [← hn] at this
  exact (packed_natDegree (by rw [hn]; exact minpoly.natDegree_pos ha) _).not_ge this

/-- Generate a polynomial parcel, as a linear function of the input
(small vector of coefficients). -/
def spawn (s n : ℕ) (p : K[X]) (v : T → K) :
    (Fin n → K) →ₗ[K] (T × Fin s → K) where
  toFun x := parcel s (p * packed x) v
  map_add' x y := lane_ext fun i => by
    simp only [map_add, lane_parcel, mul_add, coeff_add, add_smul]
  map_smul' c x := lane_ext fun i => by
    simp only [RingHom.id_apply, map_smul, lane_parcel, mul_smul_comm, coeff_smul]
    exact smul_assoc ..

omit [Fintype T] in
lemma map_spawn (κ : K →+* L) (p : K[X]) (v : T → K) (hn : 0 < n) (x : Fin n → K) :
    κ ∘ spawn s n p v x = spawn s n (p.map κ) (κ ∘ v) (κ ∘ x) := by
  change _ ∘ parcel _ _ _ = parcel _ _ _
  rw [map_parcel, Polynomial.map_mul, map_packed hn]

lemma taylor_pow_mul {p : K[X]} {α : K} (hp : p.IsRoot α) (q : K[X])
    {i j : ℕ} (h : i ≤ j) :
    (taylor α (p ^ j * q)).coeff i =
      if i = j then (eval α (derivative p)) ^ j * eval α q else 0 := by
  have hd : X ∣ taylor α p := X_dvd_iff.mpr ((taylor_coeff_zero ..).trans hp.eq_zero)
  obtain ⟨u,hu⟩ := hd
  rw [taylor_mul, taylor_pow, ← taylor_coeff_one, hu, mul_pow, mul_assoc, coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|h'
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, tsub_self, ← constantCoeff_apply,
      _root_.map_mul, _root_.map_pow, constantCoeff_apply, constantCoeff_apply,
      taylor_coeff_zero, coeff_X_mul]
  rw [ite_eq_right h'.not_ge, ite_eq_right h'.ne]

omit [Fintype T] in
lemma trow_spawn {p : K[X]} {α : K} (hp : p.IsRoot α)
    {i j : ℕ} (h : i ≤ j) (v : T → K)
    (hn : 0 < n) (hs : j * p.natDegree + n ≤ s) (x : Fin n → K) :
    trow α i (spawn s n (p ^ j) v x) =
      (if i = j then (eval α (derivative p)) ^ j * eval α (packed x) else 0) • v := by
  have hd : (p ^ j * packed x).natDegree < s := by
    refine lt_of_lt_of_le (natDegree_mul_le.trans_lt ?_) hs
    rw [natDegree_pow]
    exact Nat.add_lt_add_left (packed_natDegree hn x) _
  rw [← taylor_pow_mul hp _ h]
  exact trow_parcel _ _ hd v

/-- There is a space of scalar polynomials, divisible by `g` and
with injective evaluation, of dimension the degree of `α`. -/
lemma exists_scalar_map [Algebra K L] {α : L} (ha : IsIntegral K α)
    {g : K[X]} (hg : aeval α g ≠ 0)
    {d : ℕ} (hd : d = (minpoly K α).natDegree) (hn : g.natDegree + d ≤ n) :
    ∃ f : (Fin d → K) →ₗ[K] (Fin n → K), (∀ x, g ∣ packed (f x)) ∧
      Function.Injective (fun x => aeval α (packed (f x))) := by
  let f : (Fin d → K) →ₗ[K] (Fin n → K) :=
    lowCoeffs n ∘ₗ LinearMap.mulLeft K g ∘ₗ packed
  have hf (x) : packed (f x) = g * packed x :=
    packed_lowCoeffs (lt_of_lt_of_le (natDegree_mul_le.trans_lt
      (Nat.add_lt_add_left (packed_natDegree (by rw [hd]; exact minpoly.natDegree_pos ha) x) _)) hn)
  refine ⟨f, fun x => ⟨_, hf x⟩, ?_⟩
  intro x y h
  simp only [hf, _root_.map_mul] at h
  exact packed_aeval_injective ha hd (mul_left_cancel₀ hg h)

end OAI.NumberTheory.Transcendence.MumfordTate.F
