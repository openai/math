module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-!
# Moving the argument by a Witt increment

The one-parameter translation `move f a` is the polynomial f sampled at
`z + [t] a`, a polynomial in t and in the slots of z. We will use it with
coefficients in different ground rings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt

variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {p s : ℕ} [Fact p.Prime]

private def size (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

omit [Fact p.Prime] in
private lemma cast_size (m : σ × Fin s →₀ ℕ) :
    (size p m : ℝ) = Finsupp.weight (wt p) m := by
  simp [size, wt, Finsupp.weight_apply, Finsupp.sum]

/-- Sampling f at z + [t] a. See `eval₂_move`. -/
def move (f : WP σ s k) (a : σ → W p s k) : Polynomial (WP σ s k) :=
  ∑ m ∈ invSupport p f,
    Polynomial.monomial (size p m)
      (waeval a (MvPolynomial.monomial m (1 : k)) • invDeriv p m f)

lemma deg_move {f : WP σ s k} {d : ℝ}
    (hf : Deg (wt p) d f) (a : σ → W p s k) (j : ℕ) :
    Deg (wt p) d ((move f a).coeff j) := by
  rw [move, Polynomial.finsetSum_coeff]
  refine Deg.sum fun m _ => ?_
  rw [Polynomial.coeff_monomial]
  split
  · apply Deg.smul
    exact (hf.invDeriv m).mono <| sub_le_self _ <| by rw [← cast_size]; positivity
  · exact Deg.zero

lemma eval₂_move (f : WP σ s k) (a : σ → W p s k) (z : σ → W p s R) (t : R) :
    Polynomial.eval₂ (waeval z).toRingHom t (move f a) =
      waeval (fun i => z i + W.teich t * W.map (algebraMap k R) (a i)) f := by
  rw [show (fun i => z i + W.teich t * W.map (algebraMap k R) (a i)) =
    z + fun i => W.teich t * W.map (algebraMap k R) (a i) from funext fun i => by rw [Pi.add_apply]]
  rw [move, Polynomial.eval₂_finsetSum, waeval_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_smul, Algebra.smul_def]
  simp only [waeval_monomial, map_one, one_mul,
    Finsupp.prod, W.slot_teich_mul, W.slot_map, mul_pow, Finset.prod_mul_distrib,
    ← pow_mul', Finset.prod_pow_eq_pow_sum, map_prod, map_pow, size,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  ac_rfl

open MvPolynomial in
lemma low_of_move_eq_zero [IsDomain k] [Infinite k] (f : WP σ s k) (z : σ → W p s k) (d : ℕ)
    (h : ∀ a : σ → W p s k, ∀ j < d, waeval z ((move f a).coeff j) = 0) :
    Low (wt p) d (shift z f) := by
  classical
  intro m hm
  have hm : coeff m (shift z f) ≠ 0 := mem_support_iff.mp hm
  rw [← waeval_invDeriv_self] at hm
  rw [← cast_size, Nat.cast_le]
  by_contra! hlo
  have hmem : m ∈ invSupport p f := mem_invSupport_iff.mpr (fun hh => hm (by rw [hh, map_zero]))
  have hs : (∑ n ∈ invSupport p f, if size p n = size p m then
      monomial n (waeval z (invDeriv p n f)) else 0) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_sum, map_zero]
    let a : σ → W p s k := fun i => ⟨fun j => x (i, j)⟩
    rw [← h a _ hlo, move, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_monomial]
    split
    · rw [eval_monomial, map_smul, smul_eq_mul, waeval_monomial, map_one, one_mul, mul_comm]
    · rw [map_zero, map_zero]
  exact hm <| by
    simpa [coeff_sum_apply, ← Finset.sum_filter, hmem] using congrArg (coeff m) hs

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
