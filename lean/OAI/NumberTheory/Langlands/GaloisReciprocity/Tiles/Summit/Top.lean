module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit.Rep
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit.Newton
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit.Growth
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Height certificate from the scalar arithmetic theorem
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit

open ArithmeticGeometry.Langlands Extensions
open Polynomial Real

variable {K : Type} [Group K] [TopologicalSpace K]
  {M : Mission} {τ : URep K} {h : Nat.Primes → K}
  (ht : M.Traces τ h)

private lemma unscale {E : IntermediateField ℚ ℝ} (t : Pack.Seq E)
    (e : ∀ p j, 0 < j → (t p j : ℝ) = M.value M.d p j)
    (tr : M.Traces τ h) :
    ∃ s : Nat.Primes → ℤ → E, ∀ p, M.good p →
      (∀ j, ((s p j : ℝ) : ℂ) = τ.char (h p ^ j)) ∧
      (p.val : E)^M.d * s p 1 = t p 1 := by
  refine ⟨fun p j => if j = 0 then τ.dim else t p j.natAbs / ((p.val : E)^M.d)^j.natAbs,
    fun p hp => ⟨fun j => ?_,?_⟩⟩
  · beta_reduce; split
    next r => simp [r, URep.char]
    next r =>
      simp only [IntermediateField.coe_div, IntermediateField.coe_pow, show ((p.val : E) : ℝ) = p.val by simp]
      have hj : 0 < j.natAbs := by omega
      have nz : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
      rw [e _ _ hj, value_factor, mul_div_cancel_left₀ _ (by positivity), Mission.scalar, ite_eq_left hp]
      rcases show (j.natAbs : ℤ) = j ∨ (j.natAbs : ℤ) = -j by omega with w|w
      · rw [tr p hp _ hj, ← zpow_natCast, w]
      · rw [value_char tr hp _ (Or.inr rfl) _ hj, ← zpow_natCast, w, zpow_neg, inv_zpow, inv_inv]
  · have : (p.val : E) ≠ 0 := by exact_mod_cast p.property.ne_zero
    simp; field_simp

private lemma bound {E : IntermediateField ℚ ℝ} {R : ℝ} {d : ℕ}
    (t : ℕ → E) (σ : E →ₐ[ℚ] ℂ)
    (r : 1 ≤ R) (h : ∀ j, 0 < j → j ≤ d+1 → ‖σ (t j)‖ ≤ R)
    {Z : ℝ} (le : R^(d+1) ≤ Z) :
    ‖σ (t 1)‖ ≤ Z ∧ ∀ i, ‖σ ((poly t d).coeff i)‖ ≤ Z :=
  ⟨(h _ (by decide) (by omega)).trans ((le_self_pow₀ r (by omega)).trans le), fun i =>
    (poly_le t σ.toRingHom r (fun j g l => h _ g (Nat.le_add_right_of_le l)) i).trans
      ((pow_le_pow_right₀ r d.le_succ).trans le)⟩

private lemma sqrt_alg : IsAlgebraic ℚ (√2) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt (by norm_num)]
  rw [show (2 : ℝ) = algebraMap ℚ ℝ 2 by norm_num]
  exact isAlgebraic_algebraMap _

include ht in
public lemma top_of_scalar (ha : Pack.House (M.value M.d)) (ri : Pack.RootsIntegral (M.value M.d)) :
    Nonempty (TopPack τ M.d M.good h) := by
  obtain ⟨E,t,C,fd,sq,c,a⟩ := ha _ sqrt_alg
  let f := (algebraMap ℝ ℂ).comp (algebraMap E ℝ)
  obtain ⟨s,es⟩ := unscale t (fun p j hj => (a p j hj).1) ht
  have ps (p) (hp : M.good p) (g : K) (hg : g = h p ∨ g = (h p)⁻¹)
      (j : ℕ) (hj : 0 < j) :
      f (t p j) = (matrix M τ p g).charpoly.roots.powerSum j := by
    change (((t p j : E) : ℝ) : ℂ) = _
    rw [(a p j hj).1, value_eq ht hp g hg j hj]
  have char (p) (hp : M.good p) (g : K) (hg : g = h p ∨ g = (h p)⁻¹) :
      (matrix M τ p g).charpoly = (poly (t p) τ.dim).map f :=
    eq_poly _ _ _ (IsAlgClosed.splits _) (Matrix.charpoly_monic _)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (ps p hp g hg)
  have integ (p) (hp : M.good p) :=
    integral (t p) f _ (ps p hp _ (Or.inl rfl)) (roots_integral ht hp ri _ (Or.inl rfl)) τ.dim
  obtain ⟨B,b,w⟩ := growth (τ.dim+1) c
  have bd (p) (σ : E →ₐ[ℚ] ℂ) :
      ‖σ (t p 1)‖ ≤ exp (heightBound B p) ∧
      ∀ i, ‖σ ((poly (t p) τ.dim).coeff i)‖ ≤ exp (heightBound B p) := by
    obtain ⟨R,r,u,v⟩ := w p
    exact bound _ _ r (fun j hj l => ((a p j hj).2 σ).1.trans (u _ l)) v
  refine ⟨{
    E := E
    finiteDimensional := fd
    sqrt_two := sq
    B := B
    B_pos := b
    t := s
    t_eq := fun hp => (es _ hp).1
    trace_integral := fun {p} hp => by rw [(es p hp).2]; exact (integ p hp).1
    trace_le := fun {p} hp σ => by rw [(es p hp).2]; exact (bd p σ).1
    poly := fun p => poly (t p) τ.dim
    charpoly := fun hp => char _ hp _ (Or.inl rfl)
    charpoly_inv := fun hp => char _ hp _ (Or.inr rfl)
    coeff_integral := fun hp => (integ _ hp).2
    coeff_le := fun {p} _ i σ => (bd p σ).2 i
    root_integral := ?_
    root_inv_integral := ?_
    sharp := ?_
  }⟩
  · intro p hp α hα
    apply roots_integral ht hp ri _ (Or.inl rfl)
    rw [matrix, roots_smul]
    exact Multiset.mem_map_of_mem _ hα
  · intro p hp α hα
    apply roots_integral ht hp ri _ (Or.inr rfl)
    rw [matrix, roots_smul, roots_inverse (τ.ρ (h p)) _ (by rw [← map_mul, mul_inv_cancel,map_one])]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hα)
  · obtain ⟨D,d,w⟩ := sharp (τ.dim+1) c
    refine ⟨D,d,fun p _ i σ n hh => ?_⟩
    obtain ⟨R,r,u,v⟩ := w p n
    refine (bound (t p) σ r ?_ v).2 i
    intro j hj le
    exact (((a p j hj).2 σ).2 _ (shift_iterate n (log_p_pos p).le hh le)).trans (u _ le)

include ht in
public theorem top (a : Pack.Paper8Arithmetic) (t : Transfers M) (s : Sweeps M)
    (l : Pack.LocalPack (M.value M.d) Pack.realBase) :
    Nonempty (TopPack τ M.d M.good h) := by
  obtain ⟨house,r⟩ := scalar_result M a t s l (psum ht)
  exact top_of_scalar ht house r

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit
