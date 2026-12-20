module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Margin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter

namespace Plan

variable (p : Plan K)

theorem distance (i) {y : ℝ} (e : y ≤ p.shelf i) :
    1 + |y - dimℚ K * p.wall i| ≤
    (p.shelf i - y) + dimℚ K * (rdLog K + p.B + 20) := by
  have b : 1 + |p.shelf i - dimℚ K * p.wall i| ≤
      dimℚ K * (rdLog K + p.B + 20) := by
    unfold shelf ideal HR.vol wall
    cash only [ell_one _ (p.good.ratio i)]
  cash only [b,e]

theorem rent (i) {y δ : ℝ} (pos : 0 < δ)
    (small : δ * (p.t.a * dimℚ K * (rdLog K + p.B + 20)) ≤ p.eps / p.B)
    (e : p.u * y ≤ p.limit i) :
    p.h * (δ * (1 + |y - dimℚ K * p.wall i|)) ≤
    p.eps * (p.limit i - p.u * y) + p.eps / p.B := by
  have b := le_of_mul_le_mul_left e p.u_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p.distance i b) pos.le) p.h_pos.le).trans
  rw [mul_add,mul_add,limit,←mul_sub]
  apply add_le_add
  · rw [←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr b)
    unfold h u
    lcash only [small,pos,show 1 ≤ rdLog K + p.B + 20 by cash only]
  · unfold h
    lcash only [small,pos]

theorem sharp {ι : K →+* F} (c : Calibrated P ι)
    (C g B a : ℝ) (pc : 1 ≤ C) (pb : 1 ≤ B) (pa : 0 < a) :
    ∃ W : ℝ, ∀ p : Plan K, p.C = C → p.g = g → p.B = B → p.t.a = a →
      (∀ i, W ≤ p.w i) → Nonempty (p.Margin P ι 0) := by
  obtain ⟨δ,pos,small⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ * (a * dimℚ K * (rdLog K + B + 20)) ≤ exp (-g) / B :=
    ⟨_ / _,div_pos (by lcash only [pb]) (by lcash only [pa,pb]),
      (div_mul_cancel₀ _ (by lcash only [pa,pb])).le⟩
  obtain ⟨W,cal⟩ := eventually_atTop.mp
    (c 1 (min (a/C) (1/B)) (C*a) δ (by decide) (by lcash only [pc,pb,pa]) pos)
  refine ⟨W,?_⟩
  rintro p rfl rfl rfl rfl wide
  refine ⟨fun i => p.refCost i - p.eps/p.B,?_,?_⟩
  · simp only [sub_sub_cancel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero]
    lcash only [p.good.count]
  intro i x f e
  have wide' : W ≤ p.wall i := by unfold wall; cash only [wide i]
  have d := cal _ wide' _ ((min_le_left ..).trans (p.good.lower i))
    (p.good.upper i) (p.good.ratio i) ((min_le_right ..).trans (p.good.gap i)) x f.cube f.tagged
  norm_num only [Nat.cast_one,one_pow,one_mul] at d
  unfold refCost
  cash only [p.rent i pos small e,d]

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
