module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableBlocks
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Invariant tensors for the Borel bound

Elementary control of alternating tensors invariant under unitary conjugation on
a product of matrix algebras, by coefficients indexed on permutations. Also the
effect on coefficients of doubling the matrix size, and the count of the coefficients
indexed on permutations with a single cycle.

The main result is `PeriodData.bound`. It is stated abstractly; the application will
take the cycles to be rational group cycles of integral GL at each dyadic rank,
mapping into a fixed vector space V via stable GL homology.

The argument. We work with complex alternating tensors of degree m, on all matrices;
in the geometric application we'll restrict them to the Hermitian matrices to get
forms. Invariance under unitary conjugation implies the trace identity "simultaneous
left or right multiplication in all slots has the same effect", for *any* matrix,
by analytic continuation. We call this sliding. Assuming matrix size ≥ m, sliding
shows the tensor is determined by coefficients: its values on tuples of matrix units
with distinct rows and columns a permutation τ of those rows. If such a value is
nonzero, each cycle must use a single archimedean place.

Doubling multiplies each coefficient by a `factor τ` counting invariant binary
labelings of the rows: just expand the m slots, noting that nonvanishing summands can
only contribute for invariant labelings. If τ has multiple cycles, this factor is
strictly larger than 2. Its coefficients can thus be killed by taking a linear
combination of stabilization and doubling pullbacks that still represents the same
functional. Repeating over the finitely many such τ, we may arrange a representative
supported on full cycles (`primitiveSpace`) at every rank. By antisymmetry, all full
cycles are equivalent up to sign, and their coefficients vanish for m even. So for
m odd there is at most one scalar per place; m even, none.

If the vectors generate V and (the analytic input, to be proved later) every linear
functional has representatives at arbitrarily large stages, this gives the bound on
rational dimension: a finite independent set of vectors from cycles can be pushed to
one large stage, and arbitrary complex assignments there come from primitive tensors.
No stability range theorem, nor compatibility of representatives over all stages, is
needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel

open Stable Equiv
open scoped Matrix.Norms.Operator

variable {m : ℕ}

/-! ### From unitary invariance to a trace identity -/

section Analytic
open NormedSpace Filter Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarRing A] [StarModule ℂ A] [ContinuousStar A]

private theorem eq_of_eq_unitary {f g : A → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (eq : ∀ u ∈ unitary A, f u = g u) : f = g := by
  let := NormedAlgebra.restrictScalars ℝ ℂ A
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  apply hf.eq_of_eventuallyEq hg (z₀ := exp (0 : A))
  have hd : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℂ A).toContinuousLinearMap (0 : A) :=
    hasStrictFDerivAt_exp_zero
  rw [← hd.map_nhds_eq_of_equiv]
  refine eventually_map.mpr <| Eventually.of_forall fun a ↦ ?_
  let B (z : ℂ) := ((1 - z * Complex.I) / 2) • a - ((1 + z * Complex.I) / 2) • star a
  have hI : B Complex.I = a := by
    norm_num [B, Complex.I_mul_I]
  rw [← hI]
  refine congrFun (show (fun z ↦ f (exp (B z))) = (fun z ↦ g (exp (B z))) from ?_) Complex.I
  have hB (z) : AnalyticAt ℂ (fun w ↦ exp (B w)) z :=
    (exp_analytic _).comp (by unfold B; fun_prop)
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (fun z _ ↦ (hf _ trivial).comp (hB z))
    (fun z _ ↦ (hg _ trivial).comp (hB z)) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h ↦ Complex.ofReal_injective.ne h)
  refine ht.frequently (Eventually.of_forall ?_).frequently
  intro x
  apply eq
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (B x) = -B x
  simp [B, sub_eq_add_neg]

end Analytic

/-- Candidate for the value of a differential form at a point. -/
abbrev Tensor (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] (m : ℕ) :=
  A [⋀^Fin m]→L[ℂ] ℂ

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Invariant for conjugation, expressed by sliding simultaneous left multiplication
to simultaneous right multiplication. -/
def Sliding (t : Tensor A m) : Prop :=
  ∀ b (x : Fin m → A), t (fun i ↦ b * x i) = t (fun i ↦ x i * b)

lemma sliding_of_unitary [CompleteSpace A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
    (t : Tensor A m)
    (h : ∀ u ∈ unitary A, ∀ x : Fin m → A, t (fun i ↦ star u * x i * u) = t x) :
    Sliding t := by
  intro b x
  refine congrFun (eq_of_eq_unitary
    (f := fun b ↦ t (fun i ↦ b * x i)) (g := fun b ↦ t (fun i ↦ x i * b)) ?_ ?_ ?_) b
  · intro z _
    let p : A →L[ℂ] Fin m → A := .pi fun i ↦ (ContinuousLinearMap.mul ℂ A).flip (x i)
    exact t.toContinuousMultilinearMap.analyticAt.comp (p.analyticAt z)
  · intro z _
    let p : A →L[ℂ] Fin m → A := .pi fun i ↦ ContinuousLinearMap.mul ℂ A (x i)
    exact t.toContinuousMultilinearMap.analyticAt.comp (p.analyticAt z)
  · intro u hu
    rw [← h _ hu]
    simp [← mul_assoc, hu.1]

lemma Sliding.zero : Sliding (0 : Tensor A m) := fun _ _ ↦ rfl

lemma Sliding.add {t u : Tensor A m} (ht : Sliding t) (hu : Sliding u) :
    Sliding (t + u) := fun b x ↦ congrArg₂ (· + ·) (ht b x) (hu b x)

lemma Sliding.smul {t : Tensor A m} (ht : Sliding t) (a : ℂ) :
    Sliding (a • t) := fun b x ↦ congrArg (a • ·) (ht b x)

lemma Sliding.conj {t : Tensor A m} (ht : Sliding t) (g : Aˣ) (x : Fin m → A) :
    t (fun i ↦ (↑g⁻¹ : A) * x i * g) = t x := by
  simpa [mul_assoc] using ht (↑g⁻¹ : A) (fun i ↦ x i * g)

lemma Sliding.comp {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {t : Tensor B m} (ht : Sliding t) (p : A →L[ℂ] B)
    (hp : ∀ x y, p (x * y) = p x * p y) :
    Sliding (t.compContinuousLinearMap p) := by
  intro a x
  change t (fun i ↦ p (a * x i)) = t (fun i ↦ p (x i * a))
  simp_rw [hp]
  exact ht _ _

end

/-! ### Matrix units -/

/-- Algebra of matrices over a product of copies of ℂ. -/
abbrev Arch (S : Type*) (r : ℕ) := Mat (S → ℂ) r

variable {S : Type*} {r : ℕ}
variable [DecidableEq S]

/-- Matrix unit at a single place. -/
def cell (s : S) (i j : Rows r) : Arch S r :=
  Matrix.single i j (Pi.single s 1)

lemma cell_apply (s : S) (i j i' j' : Rows r) (s' : S) :
    cell s i j i' j' s' = if i = i' ∧ j = j' ∧ s = s' then 1 else 0 := by
  simp [cell, Matrix.single, ite_apply, Pi.single_apply, ← ite_and, and_assoc, eq_comm]

lemma cell_mul (s t : S) (i j k l : Rows r) :
    cell s i j * cell t k l = if j = k ∧ s = t then cell s i l else 0 := by
  unfold cell
  by_cases h : j = k
  · subst k
    rw [Matrix.single_mul_single_same, ← Pi.single_mul_left, Pi.single_apply]
    by_cases h' : s = t <;> simp [h']
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, ite_eq_right (fun hh ↦ h hh.1)]

variable [Fintype S]

lemma sum_cells (a : Arch S r) :
    (∑ p : Rows r × Rows r × S, a p.1 p.2.1 p.2.2 • cell p.2.2 p.1 p.2.1) = a := by
  ext i j s
  simp [Fintype.sum_prod_type, Matrix.sum_apply, cell_apply, ite_and]

/-- The coefficients: take distinct rows, with columns drawn from those same indices. -/
def coeff (e : Fin m → Rows r) (s : Fin m → S) (f : Fin m → Fin m) :
    Tensor (Arch S r) m →ₗ[ℂ] ℂ where
  toFun t := t fun i ↦ cell (s i) (e i) (e (f i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coeff_apply (e : Fin m → Rows r) (s : Fin m → S) (f) (t) :
    coeff e s f t = t fun i ↦ cell (s i) (e i) (e (f i)) := rfl

section
variable {t : Tensor (Arch S r) m}

variable {e : Fin m → Rows r}

/-- Reduction to the coefficients. The sliding matrix moves row `e i` to row `x i`. -/
theorem Sliding.reduce (ht : Sliding t) (he : Function.Injective e)
    (x y : Fin m → Rows r) (s : Fin m → S) :
    t (fun i ↦ cell (s i) (x i) (y i)) =
      ∑ f : Fin m → Fin m,
        if (∀ i, y i = x (f i) ∧ s i = s (f i)) then coeff e s f t else 0 := by
  let b := ∑ i, cell (s i) (x i) (e i)
  let v i := cell (s i) (e i) (y i)
  have leftEq (i) : cell (s i) (x i) (y i) = b * v i := by
    simp [b, v, Finset.sum_mul, cell_mul, he.eq_iff, ite_and]
  simp_rw [leftEq]
  rw [ht]
  simp only [b, v, Finset.mul_sum, cell_mul]
  rw [t.map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs with h
  · rw [coeff_apply]
    exact congrArg t (funext fun i ↦ ite_eq_left (h i))
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact t.map_coord_zero (i := i) (ite_eq_right hi)

/-- A special case where there is at most one matching. -/
lemma Sliding.reduce_single (ht : Sliding t) (he : Function.Injective e)
    (x y : Fin m → Rows r) (s : Fin m → S) (f : Fin m → Fin m)
    (hxy : ∀ i j, y i = x j → j = f i) :
    t (fun i ↦ cell (s i) (x i) (y i)) =
      if (∀ i, y i = x (f i) ∧ s i = s (f i)) then coeff e s f t else 0 := by
  rw [ht.reduce he, Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
  exact fun g _ h ↦ ite_eq_right (fun hm ↦ h (funext fun i ↦ hxy i _ (hm i).1))

lemma Sliding.coeff_eq_ite (ht : Sliding t) (he : Function.Injective e)
    {x : Fin m → Rows r} (hx : Function.Injective x) (s : Fin m → S)
    (f : Fin m → Fin m) :
    coeff x s f t =
      if (∀ i, s i = s (f i)) then coeff e s f t else 0 := by
  rw [coeff_apply, ht.reduce_single he _ _ _ f (fun i j h ↦ hx h.symm)]
  simp only [true_and]

lemma Sliding.coeff_eq (ht : Sliding t) (he : Function.Injective e)
    {x : Fin m → Rows r} (hx : Function.Injective x) (s : Fin m → S)
    (f : Fin m → Fin m) :
    coeff x s f t = coeff e s f t :=
  (ht.coeff_eq_ite he hx s f).trans (ht.coeff_eq_ite he he s f).symm

lemma Sliding.coeff_eq_zero_of_not_surjective (ht : Sliding t) (he : Function.Injective e)
    (s : Fin m → S) {f : Fin m → Fin m} (hf : ¬Function.Surjective f) :
    coeff e s f t = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp hf
  let b := 1 - cell (s j) (e j) (e j)
  let v := fun i ↦ cell (s i) (e i) (e (f i))
  have eq : (fun i ↦ v i * b) = v := by
    funext i
    have ne : e (f i) ≠ e j := fun h ↦ hj ⟨i, he h⟩
    simp [b, v, mul_sub, cell_mul, ne]
  change t v = 0
  rw [← eq, ← ht]
  apply t.map_coord_zero j
  simp [b, v, sub_mul, cell_mul]

/-- Testing zero on permutations suffices. -/
lemma Sliding.eq_zero (ht : Sliding t) (he : Function.Injective e)
    (h : ∀ s (τ : Perm (Fin m)), coeff e s τ t = 0) :
    t = 0 := by
  have hc s f : coeff e s f t = 0 := by
    by_cases hf : Function.Surjective f
    · exact h s (Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp hf))
    · exact ht.coeff_eq_zero_of_not_surjective he s hf
  ext x
  have eq : (fun i ↦ ∑ p : Rows r × Rows r × S,
      x i p.1 p.2.1 p.2.2 • cell p.2.2 p.1 p.2.1) = x := funext fun i ↦ sum_cells _
  change t x = 0
  rw [← eq, t.map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [t.map_smul_univ, ht.reduce he]
  simp [hc]

lemma Sliding.coeff_conj (ht : Sliding t) (he : Function.Injective e) (s : S)
    (τ σ : Perm (Fin m)) :
    coeff e (fun _ ↦ s) (σ * τ * σ⁻¹ : Perm (Fin m)) t =
      σ.sign • coeff e (fun _ ↦ s) τ t := by
  rw [ht.coeff_eq (he.comp σ⁻¹.injective) he]
  simpa [coeff_apply, Function.comp_def] using
    t.toAlternatingMap.map_perm (fun i ↦ cell s (e i) (e (τ i))) σ⁻¹

private lemma conj_rotate (hm : 2 ≤ m) (τ : Perm (Fin m)) (hc : τ.IsCycleOn Set.univ) :
    IsConj (finRotate m) τ := by
  have hn : (Set.univ : Set (Fin m)).Nontrivial :=
    ⟨⟨0, by omega⟩, trivial, ⟨1, by omega⟩, trivial, by simp⟩
  have hc' : τ.IsCycle :=
    Perm.isCycle_iff_exists_isCycleOn.mpr ⟨_, hn, hc, fun _ _ ↦ trivial⟩
  have hs : τ.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun i ↦ Perm.mem_support.mpr (hc.apply_ne hn trivial))
  rw [Perm.isConj_iff_cycleType_eq, cycleType_finRotate_of_le hm,
    hc'.cycleType, hs, Finset.card_univ, Fintype.card_fin]

lemma Sliding.rotate_even (ht : Sliding t) (he : Function.Injective e) (s : S)
    (hm : 2 ≤ m) (hp : Even m) :
    coeff e (fun _ ↦ s) (finRotate m) t = 0 := by
  have ho : Odd (m-1) := by rw [Nat.odd_iff]; rcases hp with ⟨k, hk⟩; omega
  have h := ht.coeff_conj he s (finRotate m) (finRotate m)
  rw [mul_inv_cancel_right, sign_finRotate, ho.neg_one_pow] at h
  apply neg_eq_self.mp
  simpa using h.symm

lemma Sliding.full_zero (ht : Sliding t) (he : Function.Injective e)
    (hm : 2 ≤ m) (h : ∀ s, coeff e (fun _ ↦ s) (finRotate m) t = 0)
    (s : Fin m → S) (τ : Perm (Fin m)) (hc : τ.IsCycleOn Set.univ) :
    coeff e s τ t = 0 := by
  rw [ht.coeff_eq_ite he he]
  split
  · next hs =>
      let i : Fin m := ⟨0, by omega⟩
      have hs' (j) : s j = s i := by
        obtain ⟨n, rfl⟩ := hc.exists_pow_eq' (Set.toFinite _)
          (Set.mem_univ i) (Set.mem_univ j)
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, ← hs, ih]
      rw [funext hs']
      obtain ⟨σ, rfl⟩ := isConj_iff.mp (conj_rotate hm τ hc)
      rw [ht.coeff_conj he, h, smul_zero]
  · rfl

end

/-- Vanishing on the coefficients indexed by one permutation. -/
def Kills (τ : Perm (Fin m)) (t : Tensor (Arch S r) m) : Prop :=
  ∀ ⦃e : Fin m → Rows r⦄, Function.Injective e → ∀ s, coeff e s τ t = 0

/-- The subspace left after killing all coefficients with multiple cycles. -/
def primitiveSpace (S : Type*) [DecidableEq S] [Fintype S] (r m : ℕ) :
    Submodule ℂ (Tensor (Arch S r) m) where
  carrier := {t | Sliding t ∧ ∀ τ : Perm (Fin m), ¬τ.IsCycleOn Set.univ → Kills τ t}
  zero_mem' := ⟨.zero, fun _ _ _ _ _ ↦ map_zero _⟩
  add_mem' ht hu := by
    refine ⟨ht.1.add hu.1, fun τ h e he s ↦ ?_⟩
    rw [map_add, ht.2 τ h he, hu.2 τ h he, add_zero]
  smul_mem' a _ ht := by
    refine ⟨ht.1.smul a, fun τ h e he s ↦ ?_⟩
    rw [map_smul, ht.2 τ h he, smul_zero]

variable (S) in
theorem primitive_bound (hm : 2 ≤ m) (hr : m ≤ size r) :
    Module.Finite ℂ (primitiveSpace S r m) ∧
    Module.finrank ℂ (primitiveSpace S r m) ≤ if Even m then 0 else Fintype.card S := by
  let e := Fin.castLEEmb hr
  let L : primitiveSpace S r m →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun s ↦
    (coeff e (fun _ ↦ s) (finRotate m)).comp (primitiveSpace S r m).subtype
  have hL : Function.Injective L := by
    refine (@LinearMap.ker_eq_bot ℂ ℂ (primitiveSpace S r m) (S → ℂ)
      _ _ _ _ _ _ _ L).mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro t h
    have ht : Sliding t.val := t.property.1
    apply Subtype.ext
    apply ht.eq_zero e.injective
    intro s τ
    by_cases hc : τ.IsCycleOn Set.univ
    · exact ht.full_zero e.injective hm (fun z ↦ congrFun h z) s τ hc
    · exact t.property.2 τ hc e.injective s
  refine ⟨Module.Finite.of_injective L hL, ?_⟩
  split_ifs with hp
  · have h0 (t) : L t = 0 := funext fun s ↦
      Sliding.rotate_even t.property.1 e.injective s hm hp
    have : Subsingleton (primitiveSpace S r m) :=
      ⟨fun _ _ ↦ hL ((h0 _).trans (h0 _).symm)⟩
    exact Module.finrank_zero_of_subsingleton.le
  · rw [← Module.finrank_pi ℂ]
    exact LinearMap.finrank_le_finrank_of_injective hL

/-! ### Doubling -/

/-- Block diagonal tangent map: first block only (false), or both blocks (true). -/
def grow (S : Type*) [Fintype S] (r : ℕ) (both : Bool) :
    Arch S r →L[ℂ] Arch S (r+1) :=
  LinearMap.toContinuousLinearMap {
    toFun x := blockMat _ _ (x, if both then x else 0)
    map_add' x y := by
      rw [← map_add]
      cases both
      · simp
      · rfl
    map_smul' c x := by
      rw [RingHom.id_apply]
      ext i j : 1
      cases i using halves_cases <;> cases j using halves_cases <;> simp
      split <;> simp
  }

omit [DecidableEq S] in
lemma grow_apply (b : Bool) (x : Arch S r) :
    grow S r b x = blockMat _ _ (x, if b then x else 0) := rfl

omit [DecidableEq S] in
lemma grow_mul (b : Bool) (x y : Arch S r) :
    grow S r b (x * y) = grow S r b x * grow S r b y := by
  rw [grow_apply, grow_apply, grow_apply, ← map_mul]
  cases b
  · simp
  · rfl

private def row (b : Bool) : Rows r → Rows (r+1) := if b then right else left

private lemma row_eq {b b' : Bool} {i j : Rows r} :
    row b i = row b' j ↔ b = b' ∧ i = j := by
  cases b <;> cases b' <;> simp [row]

lemma grow_false_cell (s : S) (i j : Rows r) :
    grow S r false (cell s i j) = cell s (left i) (left j) := by
  ext k l s'
  cases k using halves_cases <;> cases l using halves_cases <;> simp [grow_apply, cell_apply]

private lemma grow_true_cell (s : S) (i j : Rows r) :
    grow S r true (cell s i j) = ∑ b : Bool, cell s (row b i) (row b j) := by
  ext k l s'
  cases k using halves_cases <;> cases l using halves_cases <;>
    simp [grow_apply, row, cell_apply]

/-- Restricting along the two doubling maps. -/
def restrict (b : Bool) (t : Tensor (Arch S (r+1)) m) : Tensor (Arch S r) m :=
  t.compContinuousLinearMap (grow S r b)

omit [DecidableEq S] in
lemma restrict_apply (b : Bool) (t : Tensor (Arch S (r+1)) m) (x) :
    restrict b t x = t (fun i ↦ grow S r b (x i)) := rfl

omit [DecidableEq S] in
lemma Sliding.restrict {t : Tensor (Arch S (r+1)) m} (ht : Sliding t) (b : Bool) :
    Sliding (restrict b t) :=
  ht.comp _ (grow_mul b)

/-- Count of invariant binary labelings. This is 2 to the number of cycles
(including fixed points); we just use that it's >2 in the multi-cycle case. -/
def factor (τ : Perm (Fin m)) : ℕ :=
  Finset.card (Finset.univ.filter (fun b : Fin m → Bool ↦ ∀ i, b i = b (τ i)))

lemma two_lt_factor {τ : Perm (Fin m)} (h : ¬τ.IsCycleOn Set.univ) :
    2 < factor τ := by
  have h' : ¬∀ i j, τ.SameCycle i j := fun all ↦
    h ⟨by simp, fun _ _ _ _ ↦ all _ _⟩
  push Not at h'
  obtain ⟨i, j, hij⟩ := h'
  classical
  let t (_ : Fin m) := true
  let f (_ : Fin m) := false
  let b (k) := decide (τ.SameCycle i k)
  have ht : t ≠ f := fun eq ↦ by simpa [t, f] using congrFun eq i
  have hbt : b ≠ t := fun eq ↦ by simpa [b, t, hij] using congrFun eq j
  have hbf : b ≠ f := fun eq ↦ by simpa [b, f, Perm.SameCycle.rfl] using congrFun eq i
  calc
    _ < ({b, t, f} : Finset _).card := by simp [ht, hbt, hbf]
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩
      rcases hx with rfl | rfl | rfl
      · simp [b]
      · rfl
      · rfl)

lemma coeff_restrict_false (t : Tensor (Arch S (r+1)) m)
    (e : Fin m → Rows r) (s : Fin m → S) (f) :
    coeff e s f (restrict false t) = coeff (left ∘ e) s f t := by
  rw [coeff_apply, coeff_apply, restrict_apply]
  simp_rw [grow_false_cell]
  rfl

/-- Doubling acts by powers of 2 on coefficients. -/
lemma Sliding.coeff_restrict_true {t : Tensor (Arch S (r+1)) m} (ht : Sliding t)
    {e : Fin m → Rows r} (he : Function.Injective e) (s : Fin m → S) (τ : Perm (Fin m)) :
    coeff e s τ (Borel.restrict true t) = factor τ * coeff e s τ (Borel.restrict false t) := by
  rw [coeff_restrict_false, coeff_apply, restrict_apply]
  simp_rw [grow_true_cell]
  rw [t.map_sum, factor, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have he' : Function.Injective (left ∘ e) := fun _ _ h ↦ he (left_inj.mp h)
  rw [ht.reduce_single he' _ _ _ τ (fun i j h ↦ he (row_eq.mp h).2.symm)]
  simp only [row_eq, and_true, forall_and]
  rw [ite_and, ← ht.coeff_eq_ite he' he' s τ]

/-! ### Abstract rank bound -/

/-- Setting for the final linear-algebra step of our Borel bound. A stage has
cycles (just an indexing type), giving vectors and also continuous-form data:
a linear functional on potential representing tensors, to be defined in
the application by integrating associated forms over the cycle.
On passing to the next stage (false = stabilization, true = doubling),
we require compatibility of each of these two assignments. -/
structure PeriodData (V : Type*) [AddCommGroup V] (S : Type*) [Fintype S] (m : ℕ) where
  Cyc : ℕ → Type*
  value (r : ℕ) : Cyc r → V
  period (r : ℕ) : Cyc r → (Tensor (Arch S r) m →ₗ[ℂ] ℂ)
  next (r : ℕ) (b : Bool) : Cyc r → Cyc (r+1)
  stab (r : ℕ) (z : Cyc r) : value (r+1) (next r false z) = value r z
  dbl (r : ℕ) (z : Cyc r) : value (r+1) (next r true z) = value r z + value r z
  compat (r : ℕ) (z : Cyc r) (b : Bool) (t : Tensor (Arch S (r+1)) m) (ht : Sliding t) :
    period r z (restrict b t) = period (r+1) (next r b z) t

namespace PeriodData
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (P : PeriodData V S m)

/-- A representing tensor for a functional on `V`. -/
def Rep (f : V →ₗ[ℚ] ℂ) (r : ℕ) (t : Tensor (Arch S r) m) : Prop :=
  Sliding t ∧ ∀ z, P.period r z t = f (P.value r z)

private lemma weights (n : ℕ) (hn : 2 < n) :
    ∃ a b : ℂ, a * n + b = 0 ∧ a * 2 + b = 1 := by
  have : (2 : ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne)
  refine ⟨(2 - n : ℂ)⁻¹, -((2 - n : ℂ)⁻¹ * n), add_neg_cancel _, ?_⟩
  rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ this]

private lemma improve (f : V →ₗ[ℚ] ℂ) (τ : Perm (Fin m)) (hτ : ¬τ.IsCycleOn Set.univ)
    (t : Tensor (Arch S (r+1)) m) (ht : P.Rep f (r+1) t) :
    ∃ t', P.Rep f r t' ∧ Kills τ t' ∧ ∀ ρ, Kills ρ t → Kills ρ t' := by
  obtain ⟨a, b, h0, h1⟩ := weights _ (two_lt_factor hτ)
  refine ⟨a • restrict true t + b • restrict false t,
    ⟨((ht.1.restrict _).smul _).add ((ht.1.restrict _).smul _), fun z ↦ ?_⟩,
    fun e he s ↦ ?_, fun ρ hρ e he s ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, P.compat _ _ _ _ ht.1, P.compat _ _ _ _ ht.1,
      ht.2, ht.2, P.dbl, P.stab, map_add, smul_eq_mul, smul_eq_mul, ← two_mul,
      ← mul_assoc, ← add_mul, h1, one_mul]
  · rw [map_add, map_smul, map_smul, ht.1.coeff_restrict_true he, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← add_mul, h0, zero_mul]
  · have he' : Function.Injective (left ∘ e) := fun _ _ h ↦ he (left_inj.mp h)
    rw [map_add, map_smul, map_smul, ht.1.coeff_restrict_true he, coeff_restrict_false,
      hρ he', mul_zero, smul_zero, smul_zero, add_zero]

open Filter

omit [DecidableEq S] in
private lemma rep_all (f : V →ₗ[ℚ] ℂ) (hf : ∃ᶠ r in atTop, ∃ t, P.Rep f r t) (r : ℕ) :
    ∃ t, P.Rep f r t := by
  obtain ⟨n, hr, hn⟩ := frequently_atTop.1 hf r
  induction hr using Nat.decreasingInduction with
  | self => exact hn
  | of_succ r _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨restrict false t, ht.1.restrict _, fun z ↦ by rw [P.compat _ _ _ _ ht.1, ht.2, P.stab]⟩

theorem exists_primitive (f : V →ₗ[ℚ] ℂ) (hf : ∃ᶠ r in atTop, ∃ t, P.Rep f r t) (r : ℕ) :
    ∃ t : primitiveSpace S r m, P.Rep f r t := by
  classical
  have aux (s : Finset (Perm (Fin m))) (hs : ∀ τ ∈ s, ¬τ.IsCycleOn Set.univ) :
      ∃ t, P.Rep f r t ∧ ∀ τ ∈ s, Kills τ t := by
    induction s using Finset.induction_on generalizing r with
    | empty =>
      obtain ⟨t, ht⟩ := P.rep_all f hf r
      exact ⟨t, ht, by simp⟩
    | @insert τ s _ ih =>
      obtain ⟨t, ht, hk⟩ := ih (r+1) (fun ρ h ↦ hs ρ (Finset.mem_insert_of_mem h))
      obtain ⟨u, hu, huτ, hun⟩ := P.improve f τ (hs τ (Finset.mem_insert_self ..)) t ht
      refine ⟨u, hu, fun ρ h ↦ ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact huτ
      · exact hun ρ (hk ρ h)
  obtain ⟨t, ht, hk⟩ := aux (Finset.univ.filter fun τ ↦ ¬τ.IsCycleOn Set.univ)
    (fun _ h ↦ (Finset.mem_filter.mp h).2)
  exact ⟨⟨t, ht.1, fun τ h ↦ hk τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩, ht⟩

omit [DecidableEq S] in
/-- Rational rank bound given the large-stage representative theorem. -/
theorem bound (hm : 2 ≤ m)
    (gen : Submodule.span ℚ {v | ∃ r, v ∈ Set.range (P.value r)} = ⊤)
    (rep : ∀ f : V →ₗ[ℚ] ℂ, ∃ᶠ r in atTop, ∃ t, P.Rep f r t) :
    Module.Finite ℚ V ∧ Module.finrank ℚ V ≤ if Even m then 0 else Fintype.card S := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℚ
    {v | ∃ r, v ∈ Set.range (P.value r)}
  let B : Module.Basis s ℚ V :=
    Module.Basis.mk hli (by rw [Subtype.range_val, hspan, gen])
  have hits (x : s) : ∀ᶠ r in atTop, B x ∈ Set.range (P.value r) := by
    rw [show B x = x.val from Module.Basis.mk_apply ..]
    obtain ⟨r, hr⟩ := hs x.property
    filter_upwards [eventually_ge_atTop r] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact hr
    | succ n _ ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨P.next n false z, (P.stab ..).trans hz⟩
  let d := if Even m then 0 else Fintype.card S
  suffices h : ∀ b : Finset s, b.card ≤ d by
    cases finite_or_infinite s
    · let := Fintype.ofFinite s
      exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B]; exact h Finset.univ⟩
    · obtain ⟨b, -, hb⟩ := Set.infinite_univ (α := s) |>.exists_subset_card_eq (d+1)
      specialize h b
      omega
  intro b
  have hit : ∀ᶠ r in atTop, ∀ x : b, ∃ z, P.value r z = B x.val :=
    eventually_all.mpr fun x ↦ hits x.val
  obtain ⟨r, hr, hz⟩ := ((eventually_ge_atTop m).and hit).exists
  choose z hz using hz
  obtain ⟨hfin, hdim⟩ := primitive_bound S hm (hr.trans (lt_size r).le)
  let L : primitiveSpace S r m →ₗ[ℂ] (b → ℂ) :=
    LinearMap.pi fun x ↦ (P.period r (z x)).comp (primitiveSpace S r m).subtype
  have surj : Function.Surjective L := by
    intro y
    let g (x : s) := if hx : x ∈ b then y ⟨x, hx⟩ else 0
    obtain ⟨t, ht⟩ := P.exists_primitive (B.constr ℚ g) (rep _) r
    refine ⟨t, funext fun x ↦ ?_⟩
    change P.period r (z x) t = y x
    rw [ht.2, hz, B.constr_basis]
    exact dite_eq_left x.property
  have le := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_pi, Fintype.card_coe] at le
  exact le.trans hdim

end PeriodData
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel
