/-
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
This file was modified.
-/

module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitLaw
import OAI.NumberTheory.Padics.FieldPresentation
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.FieldTheory.Minpoly.IsConjRoot

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Polynomial IntermediateField Arith Arith.Local ProductFormula
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-- Algebraic and at most one at unpaid places. -/
@[expose] public def away (p : ℕ) : Subring ℂ where
  carrier := {x | IsAlgebraic ℚ x ∧ ∀ v : AwayFinitePlace p, v.val.abv x ≤ 1}
  zero_mem' := ⟨isAlgebraic_zero, fun v => by simp⟩
  one_mem' := ⟨isAlgebraic_one, fun v => by simp⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, fun v =>
    (v.val.nonarch _ _).trans (max_le (hx.2 _) (hy.2 _))⟩
  neg_mem' hx := ⟨hx.1.neg, fun v => by rw [AbsoluteValue.map_neg]; exact hx.2 v⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1, fun v => by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.val.abv.nonneg _) (hx.2 _)).trans (hy.2 _)⟩

omit [Fact p.Prime] in
public lemma away_of_integral {x : ℂ} (hx : IsIntegral ℤ x) : x ∈ away p :=
  ⟨hx.tower_top.isAlgebraic, fun v => abv_le_one_of_isIntegral v.val.nonarch hx⟩

omit [Fact p.Prime] in
private lemma inv_away : (p : ℂ)⁻¹ ∈ away p :=
  ⟨(natCast_mem (away p) p).1.inv, fun v => by rw [map_inv₀, v.property, inv_one]⟩

/-- Conjugate roots over Qp can be exchanged isometrically. -/
private lemma cp_move {u v : ℂ_[p]} (hu : IsIntegral ℚ_[p] u)
    (h : IsConjRoot ℚ_[p] u v) :
    ∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) ∧ g u = v := by
  let i := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  have lift {z : ℂ_[p]} (hz : IsIntegral ℚ_[p] z) : ∃ y, i y = z := by
    have mem : z ∈ algebraicClosure (Qpbar p) ℂ_[p] :=
      mem_algebraicClosure_iff.mpr hz.tower_top.isAlgebraic
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ..)] at mem
    exact mem
  obtain ⟨a,rfl⟩ := lift hu
  obtain ⟨b,rfl⟩ := lift (h.isIntegral hu)
  have h' : IsConjRoot ℚ_[p] a b := by
    simpa only [IsConjRoot, minpoly.algHom_eq i i.injective] using h
  obtain ⟨g,hg⟩ := isConjRoot_iff_exists_algEquiv.mp h'.symm
  refine ⟨MulSemiringAction.toAlgEquiv ℚ ℂ_[p] g, norm_smul_cp g, ?_⟩
  rw [← hg]
  exact (algebraMap_gqp_apply _ _).symm

private lemma qp_mem_closure (S : Subring ℂ_[p]) (hs : (p : ℂ_[p])⁻¹ ∈ S)
    (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
  have zp (z : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] z ∈ S.topologicalClosure := by
    refine PadicInt.denseRange_natCast.induction_on z ?_ ?_
    · exact S.isClosed_topologicalClosure.preimage
        ((continuous_algebraMap ..).comp (continuous_algebraMap ℤ_[p] ℚ_[p]))
    · intro n
      rw [PadicInt.coe_natCast, map_natCast]
      exact natCast_mem _ _
  have small : Filter.Tendsto (fun n : ℕ => ‖(p : ℚ_[p]) ^ n * x‖)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul, norm_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const x).norm
  obtain ⟨n, hn⟩ := (small.eventually (ge_mem_nhds zero_lt_one)).exists
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero n hp) x, ← inv_pow, map_mul,
    map_pow, map_inv₀, map_natCast]
  exact mul_mem (pow_mem (S.le_topologicalClosure hs) _) (zp ⟨_,hn⟩)

private lemma adjoin_mem_closure (S : Subring ℂ_[p]) (hs : (p : ℂ_[p])⁻¹ ∈ S)
    {u : ℂ_[p]} (hu : IsIntegral ℚ_[p] u) (h : u ∈ S)
    {x : ℂ_[p]} (hx : x ∈ ℚ_[p]⟮u⟯) : x ∈ S.topologicalClosure := by
  let A : Subalgebra ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with algebraMap_mem' := qp_mem_closure S hs }
  have le : ℚ_[p]⟮u⟯.toSubalgebra ≤ A := by
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hu.isAlgebraic]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (S.le_topologicalClosure h))
  exact le hx

/-- Simultaneous isometric control of all conjugates,
while approximating at a fixed place. -/
public lemma approximate (π : PadicAlgEquiv p) {I : Type} [Finite I]
    (U : Set (I → ℂ_[p])) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ R : I → ℂ, π ∘ R ∈ U ∧ (∀ i, R i ∈ away p) ∧
      ∀ σ : PadicAlgEquiv p, ∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p],
        (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ i, σ (R i) = g (π (R i)) := by
  -- First approximation by algebraic elements over Qp.
  let ι := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  have dense : DenseRange (Pi.map fun _ : I => ι) :=
    DenseRange.piMap (fun _ => UniformSpace.Completion.denseRange_coe)
  obtain ⟨a, ha⟩ := dense.exists_mem_open ho hne
  have alg : ∀ x ∈ Set.range (ι ∘ a), IsAlgebraic ℚ_[p] x := by
    rintro _ ⟨i,rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (a i)).algHom ι
  obtain ⟨u,F,_,_,hF,Fmin,contains⟩ :=
    OAI.NumberTheory.Padics.exists_integral_generator _ (Set.finite_range _) alg
  have root : aeval u F = 0 := by
    rw [← aeval_map_algebraMap ℚ_[p], Fmin, minpoly.aeval]
  have int : IsIntegral ℤ u := ⟨F,hF,root⟩
  have local_int : IsIntegral ℚ_[p] u := int.tower_top
  -- Second approximation in Z[1/p,u].
  let S := Subring.closure {u, (p : ℂ_[p])⁻¹}
  have cl : ι ∘ a ∈ closure (Set.univ.pi fun _ : I => (S : Set ℂ_[p])) := by
    rw [closure_pi_set]
    intro i _
    exact adjoin_mem_closure S (Subring.subset_closure (by simp)) local_int
      (Subring.subset_closure (by simp)) (contains _ (Set.mem_range_self i))
  obtain ⟨r,hr,hrS⟩ := mem_closure_iff.mp cl U ho ha
  refine ⟨π.symm ∘ r, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, AlgEquiv.apply_symm_apply]
  · have le : S ≤ (away p).comap π.symm := by
      refine Subring.closure_le.mpr ?_
      rintro x (rfl|rfl)
      · exact away_of_integral (int.map (π.symm.toAlgHom.restrictScalars ℤ))
      · change π.symm ((p : ℂ_[p])⁻¹) ∈ away p
        rw [map_inv₀, map_natCast]
        exact inv_away
    exact fun i => le (hrS i (Set.mem_univ i))
  · -- All conjugations act isometrically on S.
    intro σ
    let τ := (π.symm.trans σ).toAlgHom.restrictScalars ℤ
    have conj : IsConjRoot ℚ_[p] u (τ u) := by
      rw [isConjRoot_iff_aeval_eq_zero local_int, ← Fmin,
          aeval_map_algebraMap, aeval_algHom, AlgHom.comp_apply, root, map_zero]
    obtain ⟨g,hg,agree⟩ := cp_move local_int conj
    have le : S ≤ RingHom.eqLocus τ.toRingHom g.toRingHom := by
      refine Subring.closure_le.mpr ?_
      rintro x (rfl|rfl)
      · exact agree.symm
      · change τ _ = g _
        simp only [map_inv₀, map_natCast]
    refine ⟨g,hg, fun i => ?_⟩
    rw [Function.comp_apply, AlgEquiv.apply_symm_apply]
    exact le (hrS i (Set.mem_univ i))

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
