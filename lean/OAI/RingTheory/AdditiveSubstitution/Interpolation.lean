module

public import Mathlib.LinearAlgebra.Lagrange
public import OAI.RingTheory.AdditiveSubstitution.Integral

/-!
# Interpolation and descent along additive substitutions

Let `F` be an integral additive substitution with roots `j i` and corresponding
Lagrange interpolation polynomials `L i`. For a Tate series `h`, the weighted sum

`∑ i, L i(X) * h(X - j i)`

is a Tate series in `F(X)`. For polynomials of degree smaller than the degree of
`F`, interpolation gives the constant `h(0)`. Division by `F` extends the
result to arbitrary polynomials, and continuity gives the result for Tate series.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution

open OAI.Analysis.Nonarchimedean Finset

open Polynomial Lagrange in
/-- For a finite additive subgroup `S`, the polynomial `∏ x ∈ S, (X - x)` is additive. -/
theorem isAdditivePolynomial_nodal {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] [Infinite K] {ι : Type*} [Fintype ι] [Group ι]
    (j : ι → K) (h : ∀ i k, j (i * k) = j i + j k)
    (inj : Function.Injective j) : IsAdditivePolynomial p (nodal univ j) := by
  let f := nodal univ j
  change IsAdditivePolynomial p f
  refine .of_eval_add fun x y => ?_
  -- The first difference is constant by interpolation.
  have eq : f - taylor y f = C (-(f.eval y)) := by
    refine eq_of_degrees_lt_of_eval_index_eq univ inj.injOn ?_ ?_ (fun i hi => ?_)
    · exact (degree_sub_lt_left (degree_taylor ..).symm nodal_ne_zero
        (leadingCoeff_taylor ..).symm).trans_eq degree_nodal
    · exact degree_C_le.trans_lt (by exact_mod_cast Fintype.card_pos (α := ι))
    · rw [taylor_apply, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C,
        eval_nodal_at_node hi, zero_sub, neg_inj, eval_nodal, eval_nodal]
      simpa [h] using (Equiv.prod_comp (Equiv.mulLeft i) (fun k => j i + y - j k)).symm
  have e := congrArg (eval x) eq
  rw [taylor_apply, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C] at e
  rw [← sub_eq_iff_eq_add', ← neg_inj, neg_sub, e]

/-- An enumeration of the roots of an additive substitution with good reduction. -/
structure RootEnumeration (p : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    (ι : Type*) [Fintype ι] where
  substitution : Integral p K
  point : ι → K
  eval_cover_eq_zero : ∀ i, substitution.cover.eval (point i) = 0
  norm_point_le_one : ∀ i, ‖point i‖ ≤ 1
  norm_sub_eq_one : Pairwise fun i k => ‖point i - point k‖ = 1
  degree_eq_card : substitution.cover.natDegree = Fintype.card ι

namespace RootEnumeration

universe u

open Polynomial in
/-- A split integral substitution of degree `n` has `n` distinct roots
at pairwise distance one. -/
theorem exists_of_splits {p : ℕ} [Fact p.Prime] {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CharP K p] (A : Integral p K) (hs : A.cover.Splits) :
    ∃ (ι : Type u) (_ : Fintype ι) (N : RootEnumeration p K ι), N.substitution = A := by
  classical
  let s := A.cover.roots.toFinset
  have hr (x : s) : A.cover.eval (x : K) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp x.property)
  refine ⟨s, inferInstance, {
    substitution := A
    point := Subtype.val
    eval_cover_eq_zero := hr
    norm_point_le_one := fun x => A.norm_root_le (hr x)
    norm_sub_eq_one := fun x y h => A.root_gap (hr x) (hr y) (mt Subtype.ext h)
    degree_eq_card := ?_ }, rfl⟩
  rw [hs.natDegree_eq_card_roots, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots A.separable)]

/-! ## Roots from additive labels -/

section

open Polynomial Lagrange Finset

variable {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K p] [Infinite K]
    {ι : Type*} [Fintype ι] [Group ι]

/-- An additive labeling of a finite group by integral elements at pairwise distance one
gives the roots of an integral substitution. Its cover is the nodal polynomial. -/
theorem exists_of_additive (j : ι → K) (h : ∀ i k, j (i * k) = j i + j k)
    (hb : ∀ i, ‖j i‖ ≤ 1) (gap : Pairwise fun i k => ‖j i - j k‖ = 1) :
    ∃ N : RootEnumeration p K ι, N.point = j ∧ N.substitution.cover = nodal univ j := by
  classical
  have inj : Function.Injective j := fun i k e => by
    by_contra hn
    simpa [e] using gap hn
  have isAdditive := isAdditivePolynomial_nodal (p := p) j h inj
  have hu : ‖(nodal univ j).coeff 1‖ = 1 := by
    have d := eval_nodal_derivative_eval_node_eq (v := j) (mem_univ 1)
    rw [isAdditive.derivative, eval_C, eval_nodal] at d
    rw [d, norm_prod]
    exact prod_eq_one fun _ hk => gap (mem_erase.mp hk).1.symm
  refine ⟨{
    substitution := {
      cover := nodal univ j
      twist := 0
      isAdditive := isAdditive
      linear_ne_zero := norm_pos_iff.mp (hu ▸ zero_lt_one)
      linear_unit := hu
      leading_unit := by rw [nodal_monic, norm_one]
      integral := ?_ }
    point := j
    eval_cover_eq_zero := fun i => eval_nodal_at_node (mem_univ _)
    norm_point_le_one := hb
    norm_sub_eq_one := gap
    degree_eq_card := natDegree_nodal }, rfl, rfl⟩
  rw [nodal, map_prod]
  let s := UnitBall.subring (BoundedSeries K)
  apply s.prod_mem
  intro i _
  rw [map_sub, BoundedSeries.ofPolynomial_X, BoundedSeries.ofPolynomial_C]
  exact s.sub_mem BoundedSeries.norm_X_le ((BoundedSeries.C.norm_le _).trans (hb _))

end

/-! ## Interpolation weights -/

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] (N : RootEnumeration p K ι)

section Weights

open Polynomial

theorem point_injective : Function.Injective N.point := by
  intro i k e
  by_contra h
  simpa [e] using N.norm_sub_eq_one h

include N in
theorem card_pos : 0 < Fintype.card ι := N.degree_eq_card ▸ N.substitution.natDegree_cover_pos

include N in
theorem nonempty : Nonempty ι := Fintype.card_pos_iff.mp N.card_pos

open Classical

/-- The Lagrange interpolation polynomial for the root indexed by `i`. -/
def lagrangeWeight (i : ι) : K[X] := Lagrange.basis univ N.point i

theorem eval_lagrangeWeight (i k : ι) : (N.lagrangeWeight i).eval (N.point k) = if i = k then 1 else 0 := by
  split
  · next h => subst k; exact Lagrange.eval_basis_self N.point_injective.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne ‹_› (mem_univ _)

theorem sum_lagrangeWeight : ∑ i, N.lagrangeWeight i = 1 :=
  have := N.nonempty
  Lagrange.sum_basis N.point_injective.injOn univ_nonempty

theorem degree_lagrangeWeight (i : ι) : (N.lagrangeWeight i).degree < (univ : Finset ι).card := by
  rw [lagrangeWeight, Lagrange.degree_basis N.point_injective.injOn (mem_univ _), card_univ]
  exact_mod_cast Nat.pred_lt N.card_pos.ne'

theorem map_lagrangeWeight (g : K →+* K) (e : Equiv.Perm ι) (he : ∀ k, g (N.point k) = N.point (e k))
    (i : ι) : (N.lagrangeWeight i).map g = N.lagrangeWeight (e i) := by
  refine eq_of_degrees_lt_of_eval_index_eq _ N.point_injective.injOn
    (degree_map_le.trans_lt (N.degree_lagrangeWeight _)) (N.degree_lagrangeWeight _) fun k _ => ?_
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [eval_lagrangeWeight, ← he, eval_map, eval₂_at_apply, eval_lagrangeWeight]
  by_cases i = k <;> simp_all

theorem translate_lagrangeWeight [Group ι]
    (h : ∀ i k, N.point (i * k) = N.point i + N.point k) (a i : ι) :
    (N.lagrangeWeight i).comp (X - C (N.point a)) = N.lagrangeWeight (a * i) := by
  refine eq_of_degrees_lt_of_eval_index_eq _ N.point_injective.injOn ?_
    (N.degree_lagrangeWeight _) fun k _ => ?_
  · rw [degree_comp (by rw [degree_X_sub_C]; exact zero_lt_one), degree_X_sub_C, mul_one]
    exact N.degree_lagrangeWeight _
  · obtain ⟨k, rfl⟩ := (Equiv.mulLeft a).surjective k
    rw [eval_lagrangeWeight]
    simp [eval_comp, h, eval_lagrangeWeight]

/-- Below the degree of the substitution, the weighted trace is evaluation at zero. -/
theorem weighted_trace_eq_const [Infinite K] (g : K[X])
    (hg : g.degree < N.substitution.cover.degree) :
    ∑ i, N.lagrangeWeight i * g.comp (X - C (N.point i)) = C (g.eval 0) := by
  apply Polynomial.funext
  intro x
  let f := g.comp (C x - X)
  have hd : f.degree < (univ : Finset ι).card := by
    have eq : (C x - X).degree = 1 := by rw [← neg_sub, degree_neg, degree_X_sub_C]
    rw [degree_comp (eq ▸ zero_lt_one), eq, mul_one, card_univ, ← N.degree_eq_card]
    exact hg.trans_le degree_le_natDegree
  simpa only [f, lagrangeWeight, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_comp,
    eval_sub, eval_X, eval_C, sub_self, mul_comm] using
    congrArg (eval x) (Lagrange.eq_interpolate N.point_injective.injOn hd).symm

end Weights

open BoundedSeries

/-- The Lagrange weight viewed as an element of the Tate algebra. -/
def tateWeight (i : ι) : Tate K 1 := Tate.ofPolynomial 1 (N.lagrangeWeight i)

theorem ofTate_tateWeight (i) : ofTate (N.tateWeight i) = ofPolynomial (N.lagrangeWeight i) := rfl

theorem norm_tateWeight (i) : ‖N.tateWeight i‖ ≤ 1 := by
  classical
  rw [← norm_ofTate, ofTate_tateWeight, lagrangeWeight, Lagrange.basis, map_prod]
  let s := UnitBall.subring (BoundedSeries K)
  apply s.prod_mem
  intro k hk
  rw [Lagrange.basisDivisor, map_mul, map_sub, ofPolynomial_X, ofPolynomial_C, ofPolynomial_C]
  apply s.mul_mem
  · change ‖_‖ ≤ (1 : ℝ)
    rw [norm_C, norm_inv, N.norm_sub_eq_one (mem_erase.mp hk).1.symm, inv_one]
  · exact s.sub_mem norm_X_le ((C.norm_le _).trans (N.norm_point_le_one _))

theorem norm_mul_tateWeight (i : ι) (u) : ‖N.tateWeight i * u‖ ≤ ‖u‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (N.norm_tateWeight i))

theorem sum_tateWeight : ∑ i, N.tateWeight i = 1 := by
  simp [tateWeight, ← map_sum, sum_lagrangeWeight]

theorem map_tateWeight (g : K →+*₁ K) (e : Equiv.Perm ι) (he : ∀ k, g (N.point k) = N.point (e k))
    (i : ι) : Tate.map g (N.tateWeight i) = N.tateWeight (e i) := by
  rw [tateWeight, Tate.map_ofPolynomial, N.map_lagrangeWeight _ e he, tateWeight]

variable [CompleteSpace K]

/-- Translate a Tate series by minus a node. -/
def translate (i : ι) : Tate K 1 →+*₁ Tate K 1 :=
  Tate.eval₂ Tate.C (Tate.X - Tate.C (N.point i))
    ((UnitBall.subring (Tate K 1)).sub_mem Tate.norm_X_le ((Tate.C.norm_le _).trans (N.norm_point_le_one i)))

theorem translate_C (i : ι) (x : K) : N.translate i (Tate.C x) = Tate.C x := Tate.eval₂_C ..

theorem translate_ofPolynomial (i : ι) (g : Polynomial K) :
    N.translate i (Tate.ofPolynomial 1 g) =
      Tate.ofPolynomial 1 (g.comp (Polynomial.X - Polynomial.C (N.point i))) := by
  let φ := (Tate.ofPolynomial (R := K) 1).toRingHom
  have : (N.translate i).toRingHom.comp φ =
      φ.comp (Polynomial.compRingHom (Polynomial.X - Polynomial.C (N.point i))) := by
    apply Polynomial.ringHom_ext <;> simp [translate, φ, Tate.ofPolynomial_C]
    · intro a; exact Tate.eval₂_C ..
    · exact Tate.eval₂_X ..
  exact DFunLike.congr_fun this g

theorem translate_tateWeight [Group ι] (h : ∀ i k, N.point (i * k) = N.point i + N.point k) (a i : ι) :
    N.translate a (N.tateWeight i) = N.tateWeight (a * i) := by
  rw [tateWeight, translate_ofPolynomial, N.translate_lagrangeWeight h, tateWeight]

variable [Infinite K] [Fact p.Prime] [CharP K p]

theorem translate_cover (i : ι) :
    N.translate i (Tate.ofPolynomial 1 N.substitution.cover) =
      Tate.ofPolynomial 1 N.substitution.cover := by
  rw [translate_ofPolynomial]
  apply congrArg
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    N.substitution.isAdditive.eval_sub, N.eval_cover_eq_zero, sub_zero]

/-- The weighted trace of an arbitrary Tate series descends along the additive
substitution. -/
theorem isTate_weighted_trace (v : Tate K 1) :
    IsTate (reparam (compInverse (ofPolynomial N.substitution.cover)) (ofTate (∑ i,
      N.tateWeight i * N.translate i v))) := by
  let ρ := (reparam (compInverse (ofPolynomial N.substitution.cover))).comp ofTate
  change IsTate (ρ _)
  refine Tate.denseRange_ofPolynomial.induction_on v (isClosed_tateSubring.preimage ?_) ?_
  · exact ρ.continuous.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (N.translate i).continuous)
  intro g
  induction g using (InvImage.wf Polynomial.degree wellFounded_lt).induction with
  | _ g ih =>
    by_cases hd : g.degree < N.substitution.cover.degree
    · simp only [tateWeight, translate_ofPolynomial, ← map_mul, ← map_sum, N.weighted_trace_eq_const g hd]
      change IsTate (reparam _ (ofPolynomial _))
      rw [ofPolynomial_C, reparam_C]
      exact isTate_C _
    have hc := Polynomial.natDegree_pos_iff_degree_pos.mp N.substitution.natDegree_cover_pos
    have hg := Polynomial.ne_zero_of_degree_gt (hc.trans_le (not_lt.mp hd))
    -- Split by F.cover.
    rw [← EuclideanDomain.mod_add_div g N.substitution.cover]
    simp_rw [map_add, mul_add]
    rw [sum_add_distrib, map_add]
    apply IsTate.add
    · exact ih _ ((Polynomial.degree_mod_lt _ (Polynomial.ne_zero_of_degree_gt hc)).trans_le
        (not_lt.mp hd))
    · have eq : ρ (Tate.ofPolynomial 1 N.substitution.cover) = X :=
        reparam_compInverse_right N.substitution.isReversible
      simp_rw [map_mul, translate_cover, mul_left_comm _ (Tate.ofPolynomial 1 N.substitution.cover)]
      rw [← mul_sum, map_mul, eq]
      exact isTate_X.mul (ih _ (Polynomial.degree_div_lt hg hc))

end RootEnumeration

end OAI.RingTheory.AdditiveSubstitution
