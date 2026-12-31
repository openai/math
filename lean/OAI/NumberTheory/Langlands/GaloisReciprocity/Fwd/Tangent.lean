module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.Combinatorics.Langlands.RankUltra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A tangent lattice

At a fixed place, we use an auxiliary ranked lattice at infinitesimal depth.
Only its comparison property (larger overlaps than at any positive depth,
and transfer for disjointness) is exposed.
-/

@[expose] public section

noncomputable section

open Set
open Filter hiding map_inf map_sup map_bot map_top
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Combinatorics.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {v : R.Place} {s : Arith.Specialization v} {A : R.Bundle}

structure Tangent (s : Arith.Specialization v) (A : R.Bundle) where
  Cut : Type
  [lat : Lattice Cut]
  [bo : BoundedOrder Cut]
  [ranked : Ranked Cut]
  [cc : RankCC Cut]
  map : RankMono A.Cut Cut
  scale : map.scale = 1
  overlap {r : ℝ} (hr : 0 < r) (X Y) :
    rk (s.sp 0 r A X ⊓ s.sp 0 r A Y) ≤ v.weight * r * rk (map X ⊓ map Y)
  disjoint {X Y} :
    (∀ r, 0 < r → Disjoint (s.sp 0 r A X) (s.sp 0 r A Y)) → Disjoint (map X) (map Y)

attribute [instance] Tangent.lat Tangent.bo Tangent.ranked Tangent.cc

namespace Tangent

variable (t : Tangent s A)

theorem rk_map (X : A.Cut) : rk (t.map X) = rk X := by rw [RankMono.rk_apply, t.scale, one_mul]

@[simp] theorem rk_bot : rk (⊥ : t.Cut) = 0 := by rw [← t.map.map_bot, rk_map, Sb.rk_bot]

variable [s.Good]

theorem gap_le {r} (hr : 0 < r) (X Y) :
    v.weight * r * gap (t.map X) (t.map Y) ≤ gap (s.sp 0 r A X) (s.sp 0 r A Y) := by
  rw [gap, gap, mul_sub, rk_map, s.rk_sp, Arith.width, sub_zero, max_eq_left hr.le]
  exact sub_le_sub_left (t.overlap hr X Y) _

theorem le_of_sp_le {r X Y} (hr : 0 < r) (h : s.sp 0 r A X ≤ s.sp 0 r A Y) :
    t.map X ≤ t.map Y := by
  have H := t.gap_le hr X Y
  rw [gap_eq_zero.mpr h, ← mul_zero (v.weight * r),
    mul_le_mul_iff_right₀ (mul_pos v.weight_pos hr)] at H
  exact gap_eq_zero.mp (le_antisymm H (gap_nonneg _ _))

end Tangent

theorem tangent_nonempty_aux [s.Good] (hg : ∀ X Y,
    MonotoneOn (fun r => gap (s.sp 0 r A X) (s.sp 0 r A Y) / r) (Ioi 0)) :
    Nonempty (Tangent s A) := by
  let r : ℕ → ℝ := fun i => 1 / (i + 1 : ℝ)
  have hr (i) : 0 < r i := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one)
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have hu : U.f ≤ atTop := Ultrafilter.of_le _
  have : U.CI := ⟨id, tendsto_id'.mpr hu⟩
  let W (i) := Sb (v.reduce 0 (r i) A.obj)
  let c (i) := (v.weight * r i)⁻¹
  let x (X : A.Cut) : ∀ i, W i := fun i => s.sp 0 (r i) A X
  have hc (i) := mul_pos v.weight_pos (hr i)
  have hs (X i) : c i * rk (x X i) = rk X := by
    unfold x c
    rw [s.rk_sp, Arith.width, sub_zero, max_eq_left (hr i).le, inv_mul_cancel_left₀ (hc i).ne']
  have xb : x ⊥ = ⊥ := funext fun _ => s.sp_bot ..
  have xt : x ⊤ = ⊤ := funext fun _ => s.sp_top ..
  have : RankUltraBound U W c := by
    refine ⟨.of_forall fun i => inv_nonneg.mpr (hc i).le, ⟨rk (⊥ : A.Cut), .of_forall fun i => ?_⟩,
      ⟨rk (⊤ : A.Cut), .of_forall fun i => ?_⟩⟩
    · rw [← hs _ i, xb]; exact le_rfl
    · rw [← hs (⊤ : A.Cut) i, xt]; exact le_rfl
  let L := RankUltra.lim U W c
  let m : RankMono A.Cut (RankUltra U W c) := {
    toFun X := L (x X)
    monotone := fun _ _ h => L.mono (.of_forall fun _ => s.sp_mono _ _ _ h)
    map_bot := by rw [xb, map_bot]
    map_top := by rw [xt, map_top]
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply X := by
      rw [one_mul]
      exact tendsto_nhds_unique ((L.tendsto_rk (x X)).congr (hs X)) tendsto_const_nhds
  }
  refine ⟨⟨_, m, rfl, ?_, ?_⟩⟩
  · intro a ha X Y
    have hal : 0 < v.weight * a := mul_pos v.weight_pos ha
    have hri : Tendsto r U.f (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
    have hgap : gap (m X) (m Y) ≤ gap (s.sp 0 a A X) (s.sp 0 a A Y) / (v.weight * a) := by
      apply le_of_tendsto (L.tendsto_gap (x X) (x Y))
      filter_upwards [hri.eventually (ge_mem_nhds ha)] with i hi
      unfold c x
      rw [← div_eq_inv_mul, mul_comm _ (r i), mul_comm _ a, ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right (hg X Y (hr i) ha hi) v.weight_pos.le
    rw [le_div_iff₀' hal, gap, gap, s.rk_sp, Arith.width, sub_zero, max_eq_left ha.le,
      mul_sub, m.rk_apply X, show m.scale = 1 from rfl, one_mul] at hgap
    exact (sub_le_sub_iff_left _).mp hgap
  · intro X Y h
    change Disjoint (L (x X)) (L (x Y))
    rw [disjoint_iff, ← map_inf, ← map_bot L]
    exact congrArg _ (funext fun i => (h _ (hr i)).eq_bot)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
