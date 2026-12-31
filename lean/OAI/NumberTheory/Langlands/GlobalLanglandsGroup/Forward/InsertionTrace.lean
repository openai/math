module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Basic.Complex.Basic

/-! Lie insertion trace argument (P6 ex:semisimple). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Module

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Eigenvalue of sum of commuting projections. -/
private lemma exists_nat
    (P : ι → End ℂ W) (hp : ∀ i, P i * P i = P i)
    (hc : Pairwise fun i j ↦ Commute (P i) (P j))
    (s : Finset ι) {v : W} (hv : v ≠ 0)
    (c : ℂ) (h : (∑ i ∈ s, P i) v = c • v) :
    ∃ n : ℕ, c = n := by
  classical
  induction s using Finset.induction_on generalizing v c with
  | empty => exact ⟨0, by simpa [eq_comm, smul_eq_zero, hv] using h.symm⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, LinearMap.add_apply] at h
    by_cases e : P i v = 0
    · exact ih hv c (by rw [e, zero_add] at h; exact h)
    have comm : Commute (P i) (∑ j ∈ s, P j) := by
      apply Commute.sum_right
      intro j hj
      exact hc (ne_of_mem_of_not_mem hj hi).symm
    have eq := congrArg (P i) h
    rw [map_add, map_smul, ← End.mul_apply, hp, ← End.mul_apply, comm.eq,
      End.mul_apply] at eq
    obtain ⟨n,hn⟩ := ih e (c-1) (by rw [sub_smul, one_smul, ← eq, add_sub_cancel_left])
    exact ⟨n + 1, by simpa using sub_eq_iff_eq_add.mp hn⟩

private lemma exists_nat_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (t : End ℂ V →ₗ[ℂ] ℂ)
    (hc : ∀ a b, t (a*b) = t (b*a))
    (hnat : ∀ p, p*p = p → ∃ n : ℕ, t p = n) :
    ∃ n : ℕ, ∀ a, t a = n * LinearMap.trace ℂ V a := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact ⟨0, fun a ↦ by rw [Subsingleton.elim a 0]; simp⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ hx
  let R (y : V) (g : Dual ℂ V) : End ℂ V := g.smulRight y
  have mul y g z h : R y g * R z h = g z • R y h := by
    ext v
    simp [R, smul_smul, mul_comm]
  obtain ⟨n,hn⟩ := hnat (R x f) (by rw [mul,hf,one_smul])
  have rank y g : t (R y g) = n * LinearMap.trace ℂ V (R y g) := by
    rw [LinearMap.trace_smulRight]
    rw [show R y g = R y f * R x g by rw [mul,hf,one_smul],
      hc, mul, map_smul, hn, smul_eq_mul, mul_comm]
  refine ⟨n, fun a ↦ ?_⟩
  let b := finBasis ℂ V
  have ha : a = ∑ i, R (a (b i)) (b.coord i) := by
    ext y
    simpa [LinearMap.sum_apply, R, -Basis.sum_repr] using congrArg a (b.sum_repr y).symm
  rw [ha, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rank ..

variable [Fintype ι]

private lemma cyclic {A : Type*} [Semiring A] [Algebra ℂ A]
    (L : ι → A →ₐ[ℂ] End ℂ W)
    (hc : Pairwise fun i j ↦ ∀ a b, Commute (L i a) (L j b))
    (v : W) (hv : v ≠ 0) (t : A → ℂ)
    (e : ∀ a, (∑ i, L i a) v = t a • v)
    (a b : A) : t (a*b) = t (b*a) := by
  classical
  let D x := ∑ i, L i x
  have per (i : ι) : L i a * D b - D b * L i a = L i (a*b) - L i (b*a) := by
    unfold D
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i, map_mul, map_mul]
    · intro j _ ne
      rw [(hc ne.symm a b).eq, sub_self]
    · simp
  have comm : D a * D b - D b * D a = D (a*b) - D (b*a) := by
    rw [show D a = ∑ i, L i a from rfl, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simpa only [Finset.sum_sub_distrib] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ per i)
  change ∀ a, D a v = _ at e
  have eq := DFunLike.congr_fun comm v
  rw [LinearMap.sub_apply, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
    e, e, map_smul, map_smul, e, e, smul_comm (t b), sub_self, e, e, ← sub_smul] at eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq.symm).resolve_right hv)

/-- Each slot inserts endomorphisms according to an algebra representation
of a product of matrix blocks; different slots commute. A simultaneous
eigenvalue for the *sum* of insertions is a sum of traces of blocks
with natural number multiplicities. -/
theorem insertion_trace {κ : Type*} [Fintype κ] {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, Module.Finite ℂ (V j)]
    (L : ι → (∀ j, End ℂ (V j)) →ₐ[ℂ] End ℂ W)
    (hc : Pairwise fun i i' ↦ ∀ a b, Commute (L i a) (L i' b))
    (v : W) (hv : v ≠ 0) (t : (∀ j, End ℂ (V j)) →ₗ[ℂ] ℂ)
    (e : ∀ a, (∑ i, L i a) v = t a • v) :
    ∃ n : κ → ℕ, ∀ a, t a = ∑ j, n j * LinearMap.trace ℂ (V j) (a j) := by
  classical
  have per j : ∃ n : ℕ, ∀ a : End ℂ (V j),
      t (Pi.single j a) = n * LinearMap.trace ℂ (V j) a := by
    refine exists_nat_trace (t.comp (LinearMap.single ℂ (fun j ↦ End ℂ (V j)) j)) ?_ ?_
    · intro a b
      change t (Pi.single j (a*b)) = t (Pi.single j (b*a))
      rw [Pi.single_mul, Pi.single_mul]
      exact cyclic L hc v hv t e _ _
    · intro p hp
      apply exists_nat _ _ _ _ hv _ (e (Pi.single j p))
      · intro i; rw [← map_mul, ← Pi.single_mul, hp]
      · exact fun _ _ h ↦ hc h _ _
  choose n hn using per
  refine ⟨n, fun a ↦ ?_⟩
  simp_rw [← hn, ← map_sum]
  exact congrArg t (by ext j : 1; simp [Finset.sum_apply, Finset.sum_pi_single])

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
