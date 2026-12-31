module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Opposition
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Paint
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Split.SplitLength
import Mathlib.Tactic.LinearCombination

/-!
# The fourth corner

Compare manuscript "Four comparisons". The two frames
supply an approximate opposite (previous file) so that adding the prefix
barely decreases distances on the last pair. Transfer this to bound
energy savings on edges.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real Panel

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable [EvalAPI]

variable {P : Panel Ω C D} {X : C} {I : Type} [Fintype I]
variable {E : Layout X I} {u v w : I → BookPoint Ω} {η A ε : ℝ}
variable {x y ℓ : Flag (P.J X)}

variable (P E) in
public abbrev atBlock (u : I → BookPoint Ω) (i) := P.book (E.split.block i).obj (u i)

local notation "δ" => evalConst * η * A
local notation "B" => atBlock P E

private theorem before (hx : Paints P η A E u x) (hy : Paints P η A E v y) :
    √(∑ i, dist (B u i) (B v i) ^ 2) ≤ dist x y + 3*δ := by
  have d := (abs_sub_le_iff.mp (P.evalSpec.dist_error hx.fine hx.calm hy.calm)).2
  have t := dist_triangle4 (P.eval E u) x y (P.eval E v)
  rw [dist_comm y] at t
  linear_combination d + t + hx.close + hy.close

private theorem via_add (hx : Paints P η A E u x) (hl : Paints P η A E w ℓ)
    {z : I → BookPoint Ω} (hz : P.Calm z A) :
    dist (coneAdd x ℓ) (P.eval E z) ≤
      √(∑ i, dist (coneAdd (B u i) (B w i)) (B z i) ^ 2) + 3*δ := by
  have d := (abs_le.mp (P.evalSpec.add_error hx.fine hx.calm hl.calm hz)).2
  have t := (dist_coneAdd_le ..).trans (add_le_add hx.close hl.close)
  rw [dist_comm] at t
  linear_combination dist_triangle (coneAdd x ℓ) (coneAdd (P.eval E u) (P.eval E w)) (P.eval E z)
    + d + t

private theorem post (hx : Paints P η A E u x) (hy : Paints P η A E v y) (hl : Paints P η A E w ℓ)
    {z : I → BookPoint Ω} (hz : P.Calm z A)
    (ha : ∀ i, coneAdd (B u i) (B w i) = B z i) :
    dist (coneAdd x ℓ) (coneAdd y ℓ) ≤
      √(∑ i, dist (coneAdd (B u i) (B w i)) (coneAdd (B v i) (B w i)) ^ 2) + 6*δ := by
  apply (dist_triangle_right ..).trans ((add_le_add (via_add hx hl hz)
    (via_add hy hl hz)).trans ?_)
  simp only [ha, dist_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    Real.sqrt_zero, dist_comm _ (B z _)]
  exact le_of_eq (by ring)

variable {a : ι → Flag (P.J X)} {b : κ → Flag (P.J X)}

@[expose] public def fee (η A ε : ℝ) :=
  2 * (2000*A + 3*(evalConst*η*A)) * (lossFee (1000*A) ε + 9*(evalConst*η*A))

omit [EvalAPI] in
private theorem drops {Z : Type} [MetricSpace Z] [Zero Z] [CAT0Cone Z] (x y w : Z) :
    dist (coneAdd x w) (coneAdd y w) ^ 2 ≤ dist x y ^ 2 := by
  apply pow_le_pow_left₀ dist_nonneg
  simpa only [dist_self, add_zero] using dist_coneAdd_le x w y w

/-- The aggregate drop of squared distance is small, provided we can write
`u + prefix` locally as a book point of controlled amplitude. -/
public theorem Faced.aggregate (h : Faced a b ℓ x y ε)
    (hx : Paints P η A E u x) (hy : Paints P η A E v y) (hl : Paints P η A E w ℓ)
    {z : I → BookPoint Ω} (hz : P.Calm z A)
    (ha : ∀ i, coneAdd (B u i) (B w i) = B z i) :
    ∑ i, (dist (B u i) (B v i) ^ 2 -
      dist (coneAdd (B u i) (B w i)) (coneAdd (B v i) (B w i)) ^ 2) ≤ fee η A ε := by
  rw [Finset.sum_sub_distrib]
  have m := Finset.sum_le_sum (s := Finset.univ) fun i _ => drops (B u i) (B v i) (B w i)
  have bnd := before hx hy
  have save := h.loss hl.thin.1 hx.thin.1 hy.thin.1
  have am := post hx hy hl hz ha
  generalize hs : (∑ i, dist (B u i) (B v i) ^ 2) = s at *
  generalize ht : (∑ i, dist (coneAdd (B u i) (B w i)) (coneAdd (B v i) (B w i)) ^ 2) = t at *
  have pos : 0 ≤ t := by rw [← ht]; positivity
  have sq := Real.sqrt_le_sqrt m
  have up : √s + √t ≤ 2 * (2000*A + 3*δ) := by
    linear_combination sq + 2 * (bnd + dist_triangle_right x y 0 + hx.thin.1 + hy.thin.1)
  rw [← sq_sqrt pos, ← sq_sqrt (pos.trans m), sq_sub_sq]
  refine mul_le_mul up ?_ (sub_nonneg.mpr sq) (le_trans (by positivity) up)
  linear_combination bnd + save + am

/-- A lower bound for the saving on test blocks then limits
their total mass. -/
public theorem Faced.bound (h : Faced a b ℓ x y ε)
    (hx : Paints P η A E u x) (hy : Paints P η A E v y) (hl : Paints P η A E w ℓ)
    {z : I → BookPoint Ω} (hz : P.Calm z A)
    (ha : ∀ i, coneAdd (B u i) (B w i) = B z i)
    {s : Set I} {τ : ℝ}
    (hedge : ∀ i ∈ s,
      τ * len C (E.split.block i).obj ≤ dist (B u i) (B v i) ^ 2 -
        dist (coneAdd (B u i) (B w i)) (coneAdd (B v i) (B w i)) ^ 2) :
    τ * rk (E.split.part s) ≤ fee η A ε := by
  classical
  apply le_trans _ (h.aggregate hx hy hl hz ha)
  rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext; simp, Sb.rk_eq, E.split.len_part_finset,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact hedge i ‹_›
  · exact sub_nonneg.mpr (drops ..)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner
