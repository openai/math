module

public import OAI.NumberTheory.Langlands.ReductionPack.Weighted
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.FastGL
import OAI.NumberTheory.Langlands.Adele.Minkowski
import OAI.NumberTheory.Langlands.ValCompact
import OAI.NumberTheory.Langlands.ReductionPack.PackStep
import OAI.NumberTheory.Langlands.ReductionPack.PackBase
import OAI.NumberTheory.Langlands.MGL.LastRow
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# Finishing weighted reduction by shortening the last row

Minkowski packing makes the last row bounded (in a fixed compact)
after centering. This gives the `Balanced` hypothesis for binary
blocks with second size one.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open Analysis.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

open scoped FastGL Matrix

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "bk" => Blocks.bin n 1 rfl
local notation "G" => MGL (n+1) (Adele F)
local notation "M" => Levi (Blocks.bin n 1 rfl) (Adele F)
local notation "U" => Blocks.unipotent (Blocks.bin n 1 rfl) (Adele F)
local notation "K" => adelK (n+1) F

/-- Log-modulus of an idèle. -/
def lm (F : Type) [Field F] [NumberField F] : Idele F →* Multiplicative ℝ :=
  logEquiv.toMulEquiv.toMonoidHom.comp (Idele.modulus F).toMonoidHom

lemma block_det (m : M) :
    (logDet ((bk).block m)).toAdd =
      (logDet (m false)).toAdd + (logDet (m true)).toAdd := by
  change (lm F (MGL.det _)).toAdd = _
  rw [(bk).det_block, Fintype.prod_bool, mul_comm, map_mul]
  rfl

lemma delta_log (m : M) :
    Real.log ((bk).delta m) = (logDet (m false)).toAdd - n * (logDet (m true)).toAdd := by
  rw [Blocks.delta_bin, pow_one,
    Real.log_div (detNorm_pos _).ne' (pow_ne_zero _ (detNorm_pos _).ne'),
    Real.log_pow]
  rfl

lemma lm_split (t : Multiplicative ℝ) :
    (n+1 : ℝ) * (lm F (splitUnit (n+1) F t)).toAdd = t.toAdd := by
  have h := logDet_split (n := n+1) (F := F) t
  change lm F (Matrix.GeneralLinearGroup.det
    (scalar (Fin (n+1)) (splitUnit (n+1) F t))) = t at h
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow] at h
  simpa using congrArg Multiplicative.toAdd h

lemma last_block (m : M) :
    lastRow ((bk).block m) (Fin.last n) = (MGL.det (m true)).val := by
  have hl : Fin.last n = (bk).coord true (0 : Fin 1) := by
    rw [Blocks.coord_bin_true]
    exact Fin.ext (by simp)
  rw [lastRow_apply, hl]
  rw [(bk).block_apply]
  exact (Matrix.det_fin_one (m true).val).symm

lemma last_split (t : Multiplicative ℝ) (g : G) :
    lastRow (split (n+1) F t * g) (Fin.last n) =
      (splitUnit (n+1) F t).val * lastRow g (Fin.last n) := by
  rw [lastRow_apply, lastRow_apply]
  exact Matrix.diagonal_mul _ _ _ _

lemma extract (u : U) (m : M) (k : K) :
    let g := u.val * (bk).block m * k.val
    ∃ x : Idele F,
      (lastRow (centered g) ᵥ* (k.val⁻¹).val) (Fin.last n) = x.val ∧
      Real.log ((bk).delta m) = -((n+1 : ℝ) * (lm F x).toAdd) := by
  intro g
  let t := (logDet g)⁻¹
  refine ⟨splitUnit (n+1) F t * MGL.det (m true), ?_, ?_⟩
  · rw [← lastRow_mul, centered_apply, mul_assoc,
      show g * k.val⁻¹ = u.val * (bk).block m from mul_inv_cancel_right ..,
      last_split, lastRow_mul_of_mem_unip ((bk).unipotent_le_unip u.property),
      last_block]
    rfl
  · have hu : logDet u.val = 1 := by
      change lm F (MGL.det u.val) = 1
      rw [(bk).det_of_mem_unipotent u.property, map_one]
    have ht : t.toAdd = -((logDet (m false)).toAdd + (logDet (m true)).toAdd) := by
      rw [← block_det]
      change -(logDet g).toAdd = _
      unfold g
      rw [map_mul logDet, map_mul logDet, hu, one_mul,
        logDet_eq_one.mpr (detNorm_of_mem_adelK k.property), mul_one]
    rw [delta_log, map_mul]
    change _ = -((n+1 : ℝ) * ((lm F _).toAdd + (logDet (m true)).toAdd))
    rw [mul_add, lm_split, ht]
    ring

lemma cone_decay (c N p : ℝ) (hN : 0 ≤ N) (hp : 0 < p) :
    ∃ r d : ℝ, 0 < r ∧ ∀ a b : ℝ, c ≤ a - N*b →
      -(a - N*b) - p * |a+b| ≤ d - r * (|a| + |b|) := by
  let r := min (p/3) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  refine ⟨r, 2 * |c|, hr, fun a b hc => ?_⟩
  let x := a - N*b
  have hb : |b| ≤ |a+b| + |x| := calc
    _ ≤ (N+1) * |b| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ = |(a+b)-x| := by
        rw [show (a+b)-x = (N+1)*b by unfold x; ring, abs_mul,
          abs_of_pos (show 0 < N+1 by linarith)]
    _ ≤ _ := abs_sub _ _
  have ha : |a| ≤ |a+b| + |b| := by simpa using abs_sub (a+b) b
  have h : |a| + |b| ≤ 3 * |a+b| + 2 * |x| := by linarith
  have hx : |x| ≤ x + 2 * |c| := abs_le.mpr
    ⟨by change c ≤ x at hc; linarith [neg_le_abs c], by linarith [abs_nonneg c]⟩
  change -x - _ ≤ _
  linarith only [hx, mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_right (show r ≤ p/3 from min_le_left ..) (abs_nonneg (a+b)),
    mul_le_mul_of_nonneg_right (show r ≤ 1/2 from min_le_right ..) (abs_nonneg x)]

local notation "V" => Fin (n+1) → Adele F

lemma balanced : Balanced F (bk) := by
  obtain ⟨C, hC, hmink⟩ := Adele.minkowski F (n+1)
  let P (z : (V) × (K)) := (z.1 ᵥ* (z.2.val⁻¹).val) (Fin.last n)
  have hP : Continuous P :=
    (continuous_apply _).comp (continuous_fst.matrix_vecMul (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_snd).inv))
  obtain ⟨B, hb⟩ := Idele.modulus_bound ((hC.prod isCompact_univ).image hP)
  let c := -((n+1 : ℝ) * Real.log B)
  refine ⟨{g | lastRow (centered g) ∈ C},
    hC.measurableSet.preimage (continuous_lastRow.comp continuous_centered).measurable,
    ?_, c, ?_, ?_⟩
  · intro g
    obtain ⟨x, hx, h⟩ := hmink (centered g) (detNorm_centered g)
    obtain ⟨γ, hγ⟩ := exists_lastRow hx
    refine ⟨γ, ?_⟩
    have he : lastRow (rat γ) = algebraMap F (Adele F) ∘ x := by
      rw [← hγ]
      funext i
      rw [Function.comp_apply, lastRow_apply, lastRow_apply]
      rfl
    change lastRow (centered _) ∈ C
    rw [map_mul, centered_of_detNorm (detNorm_rat _), lastRow_mul, he]
    exact h
  · intro u m k h
    obtain ⟨x, hx, he⟩ := extract u m k
    have hxb := hb x ⟨(_, k), ⟨h, Set.mem_univ _⟩, hx⟩
    rw [he]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Idele.modulus F x).coe_nnreal_pos hxb) (by positivity))
  · intro p hp
    obtain ⟨r, d, hr, h⟩ := cone_decay c n p (by positivity) hp
    refine ⟨_, d, hr, fun m => ?_⟩
    rw [delta_log, block_det]
    exact h _ _


public theorem strong [HaveUnipotentDHaar F] (h : 1 ≤ n) : Strong n F := by
  induction n, h using Nat.le_induction with
  | base => exact strong_one
  | succ n _ ih =>
    exact step _ balanced (fun | false => ih | true => strong_one)

end OAI.NumberTheory.Langlands.ReductionPack
