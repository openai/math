module

public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement

/-!
# A local field presented by an integer polynomial

An integer polynomial presents a local field containing a finite family of
algebraic p-adic numbers. Krasner’s lemma gives a global algebraic generator.

Dense-subfield argument inspired by / adapting
Mathlib.Analysis.Normed.Field.Dense. This file was modified.
That source:
Copyright (c) 2026 Jiedong Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiedong Jiang
-/

namespace OAI.NumberTheory.Padics

open Polynomial Filter IntermediateField
open scoped Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]

/-- Approximation of a local element by a global element of no greater degree,
tight enough to preserve the local extension. -/
private theorem descend_aux (L : Type*) [NormedField L] [NormedAlgebra K L]
    [CharZero L] (halg : IsAlgClosure K L)
    (a : L) (ha : a ≠ 0) :
    ∃ b : L, b ≠ 0 ∧ a ∈ K⟮b⟯ ∧ IsIntegral ℚ b ∧
      (minpoly ℚ b).natDegree ≤ (minpoly K a).natDegree := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let f := minpoly K a
  have haI : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hmf : f.Monic := minpoly.monic haI
  -- Small enough perturbation for Krasner's lemma.
  let d := (f.natDegree : ℝ)
  have hd : 0 < d⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (minpoly.natDegree_pos haI))
  let cost (ε : ℝ) := ((d + 1) * ε) ^ d⁻¹ * max ‖a‖ 1
  have hc : Tendsto cost (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt cost 0 :=
      ((continuousAt_const.mul (continuousAt_id' 0)).rpow_const (.inr hd.le)).mul continuousAt_const
    have hc0 : cost 0 = 0 := by simp [cost, Real.zero_rpow hd.ne']
    simpa only [ContinuousWithinAt, hc0] using hc.continuousWithinAt (s := Set.Ioi 0)
  have sep : ∀ᶠ ε in 𝓝[>] 0, ∀ a' ∈ f.rootSet L \ {a}, cost ε < ‖a - a'‖ := by
    refine (f.rootSet_finite L).sdiff.eventually_all.mpr fun a' ha' => ?_
    exact hc.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha'.2))))
  obtain ⟨ε, hsep, hcost, hε⟩ :=
    (sep.and ((hc.eventually (gt_mem_nhds (norm_pos_iff.mpr ha))).and self_mem_nhdsWithin)).exists
  change 0 < ε at hε
  obtain ⟨g, hmg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      («K» := ℚ) (Padic.denseRange_ratCast p) hmf hε
  obtain ⟨b, hb, hdist⟩ :=
    exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval K a) hmf
      (hmg.map _) (by rw [hmg.natDegree_map, hdeg]) hcoeff (IsAlgClosed.splits _)
  change ‖a - b‖ < cost ε at hdist
  have hb0 : aeval b g = 0 := by
    simpa only [aeval_map_algebraMap] using (mem_aroots.mp hb).2
  have hbi : IsIntegral ℚ b := ⟨g, hmg, hb0⟩
  refine ⟨b, ?_, ?_, hbi, ?_⟩
  · intro hb'
    exact ((hdist.trans hcost).ne (by rw [hb', sub_zero])).elim
  · refine IsKrasner.krasner (minpoly.irreducible haI).separable (IsAlgClosed.splits _)
      hbi.tower_top fun a' h' ne => ?_
    exact hdist.trans (hsep _ ⟨(isConjRoot_iff_mem_minpoly_rootSet haI).mp h', ne.symm⟩)
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ b hb0) hmg.ne_zero).trans hdeg.ge

/-- Transfer from algebraic closure to the completion. -/
private theorem descend_cp (a : ℂ_[p]) (ha : a ≠ 0) (h : IsAlgebraic K a) :
    ∃ b : ℂ_[p], b ≠ 0 ∧ a ∈ K⟮b⟯ ∧ IsIntegral ℚ b ∧
      (minpoly ℚ b).natDegree ≤ (minpoly K a).natDegree := by
  let A := algebraicClosure K ℂ_[p]
  let a' : A := ⟨a, mem_algebraicClosure_iff.mpr h⟩
  obtain ⟨b, hb, hm, hi, hd⟩ := descend_aux (p := p) A
    (algebraicClosure.isAlgClosure ..) a'
    (fun e => ha (congrArg Subtype.val e))
  let ι := A.val.restrictScalars ℚ
  refine ⟨A.val b, (_root_.map_ne_zero A.val).mpr hb, ?_, hi.map ι, ?_⟩
  · rw [← Set.image_singleton, ← adjoin_map]
    exact ⟨a', hm, rfl⟩
  · change (minpoly ℚ (ι b)).natDegree ≤ (minpoly K (A.val a')).natDegree
    rw [minpoly.algHom_eq ι ι.injective, minpoly.algHom_eq A.val A.val.injective]
    exact hd

private theorem scale_to_integer (b : ℂ_[p]) (hb : IsIntegral ℚ b) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ (m • b) ∧ ‖m • b‖ < 1 := by
  obtain ⟨y, hy, hyi⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr hb.isAlgebraic).exists_integral_multiple
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap K ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ‖(p : ℂ_[p]) ^ j * (y • b)‖ < 1 :=
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const
      (y • b)).norm.eventually (gt_mem_nhds (by simp))).exists
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℤ) ^ j * y, mul_ne_zero (pow_ne_zero _ hp0) hy, ?_, ?_⟩
  · rw [mul_smul]
    exact hyi.smul _
  · simpa only [mul_smul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using hj

private theorem adjoin_scale (F : Type*) [Field F] [Algebra F ℂ_[p]]
    (b : ℂ_[p]) (m : ℤ) (hm : m ≠ 0) :
    F⟮m • b⟯ = F⟮b⟯ := by
  rw [zsmul_eq_mul]
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact mul_mem (_root_.intCast_mem _ _) (mem_adjoin_simple_self _ _)
  · simpa only [inv_mul_cancel_left₀ (by exact_mod_cast hm : (m : ℂ_[p]) ≠ 0)] using
      F⟮(m : ℂ_[p]) * b⟯.mul_mem
        (F⟮(m : ℂ_[p]) * b⟯.inv_mem (F⟮(m : ℂ_[p]) * b⟯.intCast_mem m))
        (mem_adjoin_simple_self _ _)

private theorem primitive (s : Set ℂ_[p]) (hs : s.Finite)
    (h : ∀ x ∈ s, IsAlgebraic K x) :
    ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic K a ∧ ∀ x ∈ s, x ∈ K⟮a⟯ := by
  let A := adjoin K s
  have := hs.fintype
  have : FiniteDimensional K A :=
    finiteDimensional_adjoin fun x hx => (h x hx).isIntegral
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K A
  obtain ⟨a, ha, hne⟩ : ∃ a : A, K⟮a⟯ = ⊤ ∧ a ≠ 0 := by
    by_cases e : a = 0
    · refine ⟨1, top_unique ?_, one_ne_zero⟩
      rw [← ha, e]
      exact adjoin_simple_le_iff.mpr (zero_mem _)
    exact ⟨a, ha, e⟩
  refine ⟨A.val a, (_root_.map_ne_zero A.val).mpr hne, ?_, ?_⟩
  · exact ((Algebra.IsIntegral.isIntegral a).map A.val).isAlgebraic
  · intro x hx
    rw [← Set.image_singleton, ← adjoin_map, ha]
    exact ⟨⟨x, subset_adjoin _ _ hx⟩, trivial, rfl⟩

/-- Arithmetic monogenic presentation containing any finite list of
given algebraic elements. -/
public theorem exists_integral_generator (s : Set ℂ_[p]) (hs : s.Finite)
    (h : ∀ x ∈ s, IsAlgebraic K x) :
    ∃ (t : ℂ_[p]) (g : ℤ[X]), t ≠ 0 ∧ ‖t‖ < 1 ∧
      g.Monic ∧ g.map (algebraMap ℤ K) = minpoly K t ∧ ∀ x ∈ s, x ∈ K⟮t⟯ := by
  obtain ⟨a, ha, hai, haS⟩ := primitive s hs h
  obtain ⟨b, hb, hab, hbi, hd⟩ := descend_cp a ha hai
  obtain ⟨m, hm, hi, hsmall⟩ := scale_to_integer b hbi
  let t := m • b
  let g := minpoly ℤ t
  have hgt : g.Monic := minpoly.monic hi
  have hle : K⟮a⟯ ≤ K⟮t⟯ := by
    rw [show K⟮t⟯ = K⟮b⟯ from adjoin_scale _ _ _ hm]
    exact adjoin_simple_le_iff.mpr hab
  refine ⟨t, g, ?_, hsmall, hgt, ?_, fun x hx => hle (haS x hx)⟩
  · rw [show t = (m : ℂ_[p]) * b from zsmul_eq_mul ..]
    exact mul_ne_zero (by exact_mod_cast hm) hb
  · refine minpoly.unique_of_degree_le_degree_minpoly K t (hgt.map _) ?_ ?_
    · rw [aeval_map_algebraMap]
      exact minpoly.aeval _ _
    have hti : IsIntegral K t := hi.tower_top
    have htq : IsIntegral ℚ t := hi.tower_top
    have := adjoin.finiteDimensional hti
    have hmQ : g.map (algebraMap ℤ ℚ) = minpoly ℚ t :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi).symm
    rw [degree_eq_natDegree (hgt.map _).ne_zero,
      degree_eq_natDegree (minpoly.ne_zero hti), Nat.cast_le, hgt.natDegree_map,
      ← hgt.natDegree_map (algebraMap ℤ ℚ), hmQ,
      ← adjoin.finrank htq, show ℚ⟮t⟯ = ℚ⟮b⟯ from adjoin_scale _ _ _ hm, adjoin.finrank hbi]
    refine hd.trans ?_
    rw [← adjoin.finrank hai.isIntegral, ← adjoin.finrank hti]
    exact finrank_le_of_le_right hle

end
end OAI.NumberTheory.Padics
