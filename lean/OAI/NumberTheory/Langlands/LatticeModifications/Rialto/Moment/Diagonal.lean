module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Plane
import Mathlib.Data.Nat.Choose.Sum

/-!
# Simultaneous polarization

Identities of moments are often supplied only on powers of a single
line. If an equality at such diagonal powers involves several
degrees, each diagonal occurs *simultaneously*. The equality extends
to any sequence of homogeneous polynomials if only finitely many
degrees are involved, by a triangular basis of finite differences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type}

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section Proof

private def podium (x : Leaf ι) : ℕ → Leaf ι := fun n => x ^ n

private def diagonals (L : V →ₗ[ℝ] Leaf ι) : Submodule ℝ (ℕ → Leaf ι) :=
  Submodule.span _ (Set.range fun x => podium (L x))

private lemma diag (L : V →ₗ[ℝ] Leaf ι) (x : V) : podium (L x) ∈ diagonals L :=
  Submodule.subset_span ⟨x, rfl⟩

private def shift (x : Leaf ι) : (ℕ → Leaf ι) →ₗ[ℝ] (ℕ → Leaf ι) where
  toFun p n := ∑ k ∈ Finset.range n, p k * x ^ (n - k) * n.choose k
  map_add' _ _ := by ext n : 1; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext n : 1; simp [Finset.smul_sum]

private lemma shift_podium (x y : Leaf ι) :
    shift x (podium y) = podium (y + x) - podium y := by
  funext n
  simp [shift, podium, add_pow, Finset.sum_range_succ]

private lemma shift_low {p} {n : ℕ} (hp : ∀ k < n, p k = 0) (x : Leaf ι) (j) (hj : j ≤ n) :
    shift x p j = 0 := by
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_eq_zero fun k hk => by rw [hp k ((Finset.mem_range.mp hk).trans_le hj),
    zero_mul, zero_mul]

private lemma shift_top {p} {n : ℕ} (hp : ∀ k < n, p k = 0) (x : Leaf ι) :
    shift x p (n + 1) = ((n + 1 : ℕ) : ℝ) • (x * p n) := by
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero]
  · rw [zero_add, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring
  · intro k hk
    rw [hp k (Finset.mem_range.mp hk), zero_mul, zero_mul]

variable (L : V →ₗ[ℝ] Leaf ι)

private lemma shift_diag (x : V) {p} (hp : p ∈ diagonals L) : shift (L x) p ∈ diagonals L := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    rw [shift_podium, ← map_add]
    exact (diagonals L).sub_mem (diag L _) (diag L _)
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

private lemma flash (onto : ∀ i, X i ∈ Set.range L) {n : ℕ} {p}
    (hp : IsHomogeneous p n) :
    ∃ q ∈ diagonals L, (∀ k < n, q k = 0) ∧ q n = p := by
  refine list_induction hp ⟨0, zero_mem _, by simp⟩ ?_ ?_ ?_
  · rintro _ _ _ _ ⟨q, hq, hq', rfl⟩ ⟨r, hr, hr', rfl⟩
    exact ⟨_, add_mem hq hr, fun _ hk => by rw [Pi.add_apply, hq' _ hk, hr' _ hk, add_zero], rfl⟩
  · rintro s _ _ ⟨q, hq, hq', rfl⟩
    exact ⟨_, Submodule.smul_mem _ s hq, fun _ hk => by rw [Pi.smul_apply, hq' _ hk, smul_zero], rfl⟩
  · clear hp p
    rintro ls rfl
    induction ls with
    | nil => exact ⟨_, diag L 0, by simp [podium]⟩
    | cons i ls ih =>
      obtain ⟨q, hq, hq', eq⟩ := ih
      obtain ⟨x, hx⟩ := onto i
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      refine ⟨_, Submodule.smul_mem _ (((ls.length + 1 : ℕ) : ℝ)⁻¹)
        (shift_diag L x hq), ?_, ?_⟩
      · intro k hk
        rw [Pi.smul_apply, shift_low hq' _ _ (Nat.lt_succ_iff.mp hk), smul_zero]
      · rw [Pi.smul_apply, shift_top hq', inv_smul_smul₀, hx, eq]
        positivity

private lemma hom_diag (width : ∀ x, IsHomogeneous (L x) 1)
    {p} (hp : p ∈ diagonals L) (n : ℕ) : IsHomogeneous (p n) n := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    simpa [podium] using (width x).pow n
  | zero => exact isHomogeneous_zero ..
  | add _ _ _ _ ih jh => exact ih.add jh
  | smul _ _ _ ih => exact (homogeneousSubmodule _ _ _).smul_mem _ ih

private lemma flash_all (width : ∀ x, IsHomogeneous (L x) 1)
    (onto : ∀ i, X i ∈ Set.range L)
    {p : ℕ → Leaf ι} (hp : ∀ k, IsHomogeneous (p k) k) (n : ℕ) :
    ∃ q ∈ diagonals L, ∀ k < n, q k = p k := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, eq⟩ := ih
    obtain ⟨r, hr, below, top⟩ := flash L onto ((hp n).sub (hom_diag L width hq n))
    refine ⟨_, add_mem hr hq, fun k hk => ?_⟩
    rw [Pi.add_apply]
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|hk
    · rw [top, sub_add_cancel]
    · rw [below k hk, zero_add, eq k hk]

end Proof

/-- Transfer linear identities involving only finitely many degrees,
known on powers of linear forms, to arbitrary homogeneous sequences. -/
@[elab_as_elim]
lemma diagonal_induction (n : ℕ) (L : V →ₗ[ℝ] Leaf ι) {P : (ℕ → Leaf ι) → Prop}
    {p} (hp : ∀ k, IsHomogeneous (p k) k)
    (width : ∀ x, IsHomogeneous (L x) 1)
    (onto : ∀ i, X i ∈ Set.range L)
    (zero : P 0)
    (add : ∀ q r, P q → P r → P (q + r))
    (smul : ∀ (s : ℝ) q, P q → P (s • q))
    (finite : ∀ q r, (∀ k ≤ n, q k = r k) → P q → P r)
    (powers : ∀ x, P (fun k => L x ^ k)) : P p := by
  obtain ⟨q, hq, e⟩ := flash_all L width onto hp (n + 1)
  refine finite q p (fun k hk => e k (Nat.lt_succ_of_le hk)) ?_
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun r x _ => smul r x) hq
  rintro _ ⟨x, rfl⟩
  exact powers x

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
