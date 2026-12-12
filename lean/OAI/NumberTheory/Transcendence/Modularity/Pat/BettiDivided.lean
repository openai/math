module

public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RepresentationTheory.Basic

/-! # Binary tensor-power coefficients

Weight matrices over any commutative ring. These act on columns;
we use bit-word tensors whose entries depend only
on the number of set bits (this specifies the integral convention).
Thus we work *inside* symmetric tensors, not the Sym algebra quotient.
Entry formula by polynomials; compatibility with tensor powers
computed in these coordinates via `MatrixApprox.piKronecker`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

namespace DP

open Matrix Polynomial MatrixApprox Finset

variable {R S : Type} [CommRing R] [CommRing S]
variable {m : ℕ}

abbrev Bit (m : ℕ) := Fin m → Fin 2

/-- Collapsing equal coordinates in a symmetric tensor: count seconds. -/
def count (b : Bit m) : Fin (m + 1) :=
  ⟨#{j | b j = 1}, Nat.lt_succ_of_le (by simpa using Finset.card_filter_le univ (fun j => b j = 1))⟩

theorem count_surjective : Function.Surjective (@count m) := by
  intro j
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq
    (show j.val ≤ #(univ : Finset (Fin m)) by simpa using Nat.le_of_lt_succ j.isLt)
  refine ⟨fun a => if a ∈ s then 1 else 0, Fin.ext ?_⟩
  simpa [count] using hs

theorem count_perm (b : Bit m) (σ : Equiv.Perm (Fin m)) :
    count (b ∘ σ) = count b := by
  apply Fin.ext
  simpa [count, sum_boole] using Equiv.sum_comp σ (fun a => if b a = 1 then (1 : ℕ) else 0)

/-- Pure-power column. -/
def pure (m : ℕ) (v : Fin 2 → R) (j : Fin (m + 1)) : R :=
  (v 0) ^ (m - j.val) * (v 1) ^ j.val

theorem pure_count (b : Bit m) (v : Fin 2 → R) :
    pure m v (count b) = ∏ a, v (b a) := by
  have e := card_filter_add_card_filter_not (s := univ) (fun a => b a = 1)
  rw [card_univ, Fintype.card_fin] at e
  unfold pure count
  dsimp
  rw [Nat.sub_eq_of_eq_add' e.symm, ← prod_const, ← prod_const, mul_comm,
    ← prod_filter_mul_prod_filter_not univ (fun a => b a = 1)]
  congr 1
  · exact prod_congr rfl fun _ ha => congrArg v (mem_filter.mp ha).2.symm
  · refine prod_congr rfl fun a ha => congrArg v ?_
    have := (mem_filter.mp ha).2
    omega

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Col (m : ℕ) (R : Type) := Fin (m + 1) → R
abbrev MatDP (m : ℕ) (R : Type) := Matrix (Fin (m + 1)) (Fin (m + 1)) R

/-- Into tensor power coordinates. -/
def into : Col m R →ₗ[R] (Bit m → R) :=
  LinearMap.funLeft R R count

theorem into_injective : Function.Injective (into (m := m) (R := R)) :=
  fun _ _ h => funext fun j => by
    obtain ⟨b, rfl⟩ := count_surjective j
    exact congrFun h b

theorem into_range (t : Bit m → R) :
    (∃ c, into c = t) ↔ Function.FactorsThrough t count := by
  rw [Function.factorsThrough_iff]
  exact exists_congr fun _ => eq_comm

theorem into_perm (c : Col m R) (b : Bit m) (σ : Equiv.Perm (Fin m)) :
    into c (b ∘ σ) = into c b := congrArg c (count_perm b σ)

theorem into_pure (v : Fin 2 → R) :
    into (pure m v) = piKVec (fun _ : Fin m => v) :=
  funext fun b => pure_count b v

def mat (m : ℕ) (A : Mat R) : MatDP m R :=
  .of fun j k => (pure m (fun i => C (A i 0) + C (A i 1) * X) j).coeff k.val

/-- Generating function with X keeping track of seconds. -/
theorem pureX_mul (A : Mat R) :
    into (pure m (fun i => C (A i 0) + C (A i 1) * X)) =
      ((piKronecker (fun _ : Fin m => A)).map C) *ᵥ into (pure m ![1, X]) := by
  rw [into_pure, into_pure, ← piKronecker_map, piKronecker_mulVec]
  congr 1
  funext _ i
  simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem mat_count (A : Mat R) (b : Bit m) (k) :
    mat m A (count b) k =
      ∑ c : Bit m, (piKronecker (fun _ : Fin m => A) b c) * (if count c = k then 1 else 0) := by
  rw [show mat m A (count b) k = _ from
    congrArg (fun y => coeff y k.val) (congrFun (pureX_mul A) b)]
  dsimp only [mulVec, dotProduct, Matrix.map_apply]
  rw [finsetSum_coeff]
  refine sum_congr rfl fun c _ => ?_
  change (C _ * pure m ![1, X] (count c)).coeff _ = _
  simp [pure, coeff_C_mul, coeff_X_pow, Fin.val_inj, eq_comm]

theorem into_mat (A : Mat R) (c : Col m R) :
    into ((mat m A) *ᵥ c) =
      piKronecker (fun _ : Fin m => A) *ᵥ into c := by
  funext b
  change (∑ k, mat m A (count b) k * c k) = ∑ d : Bit m, _ * c (count d)
  simp_rw [mat_count, sum_mul, mul_assoc]
  rw [sum_comm]
  simp

theorem mat_pure (A : Mat R) (v : Fin 2 → R) :
    mat m A *ᵥ pure m v = pure m (A *ᵥ v) := by
  apply into_injective
  rw [into_mat, into_pure, into_pure, piKronecker_mulVec]

theorem mat_one (m) : mat m (1 : Mat R) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  apply into_injective
  rw [into_mat, piKronecker_one, one_mulVec, one_mulVec]

theorem mat_mul (A B : Mat R) : mat m (A * B) = mat m A * mat m B := by
  apply Matrix.ext_of_mulVec_single
  intro k
  apply into_injective
  rw [← mulVec_mulVec, into_mat, into_mat, into_mat, mulVec_mulVec,
    ← piKronecker_mul]

theorem mat_map (A : Mat R) (f : R →+* S) :
    mat m (A.map f) = (mat m A).map f := by
  ext j k
  obtain ⟨b, rfl⟩ := count_surjective j
  simp [mat_count, piKronecker_map, apply_ite f]

theorem mat_zero_deg (A : Mat R) : mat 0 A = 1 := by
  ext j k
  fin_cases j; fin_cases k
  simp [mat, pure]

theorem mat_upper {A : Mat R} (h : A 1 0 = 0)
    {j k : Fin (m + 1)} (hk : k ≤ j) :
    mat m A j k =
      if k = j then A 0 0 ^ (m - j.val) * A 1 1 ^ j.val else 0 := by
  simp only [mat, of_apply, pure, h, map_zero, zero_add]
  rw [mul_pow, ← mul_assoc, coeff_mul_X_pow']
  rcases hk.eq_or_lt with rfl | hk
  · simp [coeff_zero_eq_eval_zero]
  · simp [not_le_of_gt (show k.val < j.val from hk), hk.ne]

/-- Pair with a pure covector. -/
def eval (v : Fin 2 → R) : Col m R →ₗ[R] R :=
  (dotProductBilin R R (piKVec (fun _ : Fin m => v))).comp into

theorem eval_apply (v : Fin 2 → R) (c : Col m R) :
    eval v c = (piKVec (fun _ : Fin m => v)) ⬝ᵥ (into c) := rfl

theorem eval_mat (v : Fin 2 → R) (A : Mat R) (c : Col m R) :
    eval v (mat m A *ᵥ c) = eval (v ᵥ* A) c := by
  rw [eval_apply, eval_apply, into_mat, dotProduct_mulVec, piKronecker_vecMul]

theorem eval_pure (v w : Fin 2 → R) :
    eval v (pure m w) = (v ⬝ᵥ w) ^ m := by
  rw [eval_apply, into_pure, piKVec_dotProduct, prod_const, card_univ, Fintype.card_fin]

theorem eval_smul (a : R) (v : Fin 2 → R) (c : Col m R) :
    eval (a • v) c = a ^ m * eval v c := by
  rw [eval_apply, eval_apply, piKVec_smul_const, smul_dotProduct]
  simp

theorem eval_map (f : R →+* S) (v : Fin 2 → R) (c : Col m R) :
    eval (f ∘ v) (f ∘ c) = f (eval v c) := by
  rw [eval_apply, eval_apply]
  simp [dotProduct, into, piKVec]

theorem pure_smul (a : R) (v : Fin 2 → R) :
    pure m (a • v) = a ^ m • pure m v := by
  apply into_injective
  rw [into_pure, piKVec_smul_const, map_smul, into_pure, Fintype.card_fin]

variable (R) in
/-- Weight Matrix monoid morphism. -/
def wt (m i : ℕ) : Mat R →* MatDP m R where
  toFun A := A.det ^ i • mat m A
  map_one' := by rw [det_one, one_pow, one_smul, mat_one]
  map_mul' A B := by rw [det_mul, mul_pow, mat_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem wt_apply (m i) (A : Mat R) : wt R m i A = A.det ^ i • mat m A := rfl

theorem wt_map (m i) (f : R →+* S) (A : Mat R) :
    wt S m i (A.map f) = (wt R m i A).map f := by
  ext
  simp [wt_apply, mat_map, f.map_det]

theorem wt_zero (i) (A : Mat R) :
    wt R 0 i A = A.det ^ i • 1 :=
  by rw [wt_apply, mat_zero_deg]

theorem wt_untwist (m) (A : Mat R) :
    wt R m 0 A = mat m A := by rw [wt_apply, pow_zero, one_smul]

/-! ## Weight coefficients tensored with a test -/

open scoped Matrix.Module

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module R V]

variable (R V) in
/-- Weight acting on weight-test tensor via first coordinate. -/
def linear (m i : ℕ) : Representation R (Mat R) (Col m V) where
  toFun A := Algebra.lsmul R R (Col m V) (wt R m i A)
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]

theorem linear_apply (i) (A : Mat R) (c : Col m V) (j) :
    linear R V m i A c j = ∑ k, wt R m i A j k • c k := rfl

theorem linear_scalar (i) (A : Mat R) (c : Col m R) :
    linear R R m i A c = wt R m i A *ᵥ c := rfl

theorem linear_comm [Module R W] (i) (A : Mat R) (c : Col m V) (f : V →ₗ[R] W) :
    linear R W m i A (f ∘ c) = f ∘ (linear R V m i A c) :=
  (map_smul (LinearMap.mapMatrixModule _ f) (wt R m i A) c).symm

theorem linear_map [Module S W] {σ : R →+* S} (i) (A : Mat R) (c : Col m V)
    (f : V →ₛₗ[σ] W) :
    linear S W m i (A.map σ) (f ∘ c) = f ∘ (linear R V m i A c) := by
  ext
  simp [linear_apply, wt_map]

theorem linear_zero (i) (A : Mat R) (c : Col 0 V) :
    linear R V 0 i A c = A.det ^ i • c := by
  rw [show linear R V 0 i A c = wt R 0 i A • c from rfl, wt_zero, smul_assoc, one_smul]

variable {G : Type} [Monoid G]

/-- Weight tensor a test on another vector space. -/
def tensor (m i : ℕ) (σ : G →* Mat R) (ρ : Representation R G V) :
    Representation R G (Col m V) where
  toFun g := (linear R V m i (σ g)).comp ((ρ g).compLeft _)
  map_one' := by simp; rfl
  map_mul' g h := by
    rw [map_mul, map_mul, map_mul]
    exact LinearMap.ext fun c => congrArg (linear R V m i (σ g))
      (linear_comm i (σ h) (ρ h ∘ c) (ρ g))

theorem tensor_apply (m i) (σ : G →* Mat R) (ρ : Representation R G V) (g : G) (c) :
    tensor m i σ ρ g c = linear R V m i (σ g) (ρ g ∘ c) := rfl

theorem tensor_map [Module S W] (m i)
    (σ : G →* Mat R) (ρ : Representation R G V)
    (σ' : G →* Mat S) (ρ' : Representation S G W)
    (g : G) {b : R →+* S} (f : V →ₛₗ[b] W)
    (h : (σ g).map b = σ' g) (hf : ∀ v, f (ρ g v) = ρ' g (f v)) (c) :
    tensor m i σ' ρ' g (f ∘ c) = f ∘ (tensor m i σ ρ g c) := by
  rw [tensor_apply, tensor_apply, ← linear_map, h]
  exact congrArg _ (funext fun _ => (hf _).symm)

/-! ## Upper triangular filtration -/

variable (R V) in
def step (m : ℕ) (k : ℕ) : Submodule R (Col m V) :=
  Submodule.pi {j | k ≤ j.val} fun _ => ⊥

theorem mem_step {k} {c : Col m V} :
    c ∈ step R V m k ↔ ∀ j, k ≤ j.val → c j = 0 := Iff.rfl

variable (R V) in
theorem step_mono (m) : Monotone (step R V m) :=
  fun _ _ h _ hc => mem_step.mpr fun _ hj => mem_step.mp hc _ (h.trans hj)

theorem step_bot : step R V m 0 = ⊥ :=
  bot_unique fun _ hc => funext fun _ => mem_step.mp hc _ (Nat.zero_le _)

theorem step_top : step R V m (m + 1) = ⊤ :=
  top_unique fun _ _ => mem_step.mpr fun j hj => False.elim (not_lt_of_ge hj j.isLt)

variable {A : Mat R} {c : Col m V} {k : ℕ}

theorem step_test (f : Module.End R V) (hc : c ∈ step R V m k) :
    f ∘ c ∈ step R V m k :=
  mem_step.mpr fun j hj => by simp [mem_step.mp hc j hj]

theorem step_eval (i) (h : A 1 0 = 0) (hc : c ∈ step R V m (k + 1))
    {j : Fin (m + 1)} (hj : k ≤ j.val) :
    linear R V m i A c j =
      (A.det ^ i * (A 0 0 ^ (m - j.val) * A 1 1 ^ j.val)) • c j := by
  rw [linear_apply, wt_apply, Fintype.sum_eq_single j]
  · simp [mat_upper h (le_refl j)]
  · intro l hl
    by_cases lt : l ≤ j
    · simp [mat_upper h lt, hl]
    · simp [mem_step.mp hc l (by omega)]

theorem step_stable (i) (h : A 1 0 = 0) (hc : c ∈ step R V m k) :
    linear R V m i A c ∈ step R V m k := by
  refine mem_step.mpr fun j hj => ?_
  rw [step_eval i h (step_mono R V m k.le_succ hc) hj, mem_step.mp hc j hj, smul_zero]

theorem step_lower (i) (h : A 1 0 = 0) (hc : c ∈ step R V m (k + 1)) :
    linear R V m i A c -
      (A.det ^ i * (A 0 0 ^ (m - k) * A 1 1 ^ k)) • c ∈ step R V m k := by
  refine mem_step.mpr fun j hj => ?_
  rw [Pi.sub_apply, Pi.smul_apply, step_eval i h hc hj]
  rcases hj.eq_or_lt with e | lt
  · rw [e, sub_self]
  · rw [mem_step.mp hc j lt, smul_zero, smul_zero, sub_self]

end DP

end OAI.NumberTheory.Transcendence.Modularity.Pat
