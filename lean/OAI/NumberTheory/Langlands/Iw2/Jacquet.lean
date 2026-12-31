module

public import OAI.NumberTheory.Langlands.Iw2.Separation
public import OAI.NumberTheory.Langlands.HilbRep.Sm
public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.SmRep.AvgBasic
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Jacquet module controls U

Injectivity of Jacquet projection on Iwahori invariants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Iw2

open Langlands

open Langlands.MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K
local notation "L" => maxK 2 K
local notation "ϖ" => uniformizer K
local notation "q" => resCard K

open Langlands.BZ Filter
open scoped _root_.Topology

local notation "j" => jacquetProj 1 1 (rfl : 1 + 1 = 2)
local notation "J" => jacquet 1 1 (rfl : 1 + 1 = 2)

variable (π : SmRep (MGL 2 K))

attribute [local instance] residues

/-- The scalar relating U projection to normalized Jacquet Levi action. -/
def jScalar (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] : ℂ :=
  (resCard K : ℂ) * deltaHalf (d (uniformizer K) 1)

lemma jacquetProj_U (x : π) :
    j π (U π.ρ x) = jScalar K • (J π).ρ (d ϖ 1) (j π x) := by
  rw [U_apply, map_sum]
  simp only [π.ρ_mul, jacquetProj_unipotent _ _ _ _ (u_unip _)]
  rw [Finset.sum_const, Finset.card_univ, card_residues, ← Nat.cast_smul_eq_nsmul ℂ,
    a, diag2, jacquetProj_block, smul_smul]
  rfl

variable {π}

/-- Powers of U on invariants, via positive diagonals and projection. -/
private lemma U_pow {x : π} (hx : Fixed π.ρ x) (k : ℕ) :
    (U π.ρ ^ k) x = q ^ k • π.avg (I K) (π.ρ (a K ^ k) x) := by
  induction k generalizing x with
  | zero => simp [π.avg_fixed (compact_I K) hx]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih hx.apply_U, U_apply, map_sum, map_sum]
    have h (z : resField K) : u ((ϖ : K) ^ k * (rep z : K)) ∈ I K := by
      apply u_mem
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K).le)).trans (rep_norm z)
    simp only [← π.ρ_mul, ← mul_assoc, a_pow_u]
    simp only [mul_assoc, π.ρ_mul, π.avg_ρ (compact_I K) (h _)]
    rw [Finset.sum_const, Finset.card_univ, card_residues, pow_succ, pow_succ,
      π.ρ_mul, mul_smul]

variable (K) in
lemma norm_jScalar : ‖jScalar K‖ = Real.sqrt q := by
  simp [jScalar, deltaHalf_apply, d, LocalChar.norm_normPow]
  have hq : 0 < (q : ℝ) := by exact_mod_cast lt_trans zero_lt_one (one_lt_resCard K)
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_inv,
    ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos_of_pos hq).ne', Real.mul_self_sqrt hq.le]

private lemma eventually_zero {x : π} (hx : j π x = 0) :
    ∀ᶠ k : ℕ in atTop, π.avg (I K) (π.ρ (a K ^ k) x) = 0 := by
  let N := (Blocks.bin 1 1 (show 1 + 1 = 2 from rfl)).unipotent K
  let b := blockHom (K := K) 1 1 (show 1 + 1 = 2 from rfl)
  have h : x ∈ (π.relationSub N.subtypeₜ 1 b).toSubmodule :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  clear hx
  change x ∈ (Submodule.span ℂ _ : Submodule ℂ π) at h
  induction h using Submodule.span_induction with
  | zero => simp
  | add y z _ _ ih ih' =>
    filter_upwards [ih, ih'] with k hk hk'
    rw [map_add, map_add, hk, hk', add_zero]
  | smul c y _ ih =>
    filter_upwards [ih] with k hk
    rw [map_smul, map_smul, hk, smul_zero]
  | mem x hx =>
    obtain ⟨m, n, v, rfl⟩ := hx
    have : ∃ z, b m * (n : G) = u z * b m := by
      obtain ⟨X, rfl⟩ := (radEquiv 1 1 rfl).surjective n
      rw [coe_radEquiv]
      dsimp [b]
      rw [block₂_mul_rad₂]
      simp only [mul_left_inj]
      exact (exists_u (rad₂_mem_unipotent ..)).imp fun _ e => e.symm
    obtain ⟨z, hz⟩ := this
    have ht : Tendsto (fun k : ℕ => (ϖ : K) ^ k * z) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (norm_uniformizer_lt_one K)).mul_const z)
    filter_upwards [ht.norm.eventually (ge_mem_nhds (show ‖(0 : K)‖ < 1 by simp))] with k hk
    change π.avg (I K) (π.ρ (a K ^ k)
      (π.ρ (b m) (π.ρ (n : G) v - (1 : ℂ) • v))) = 0
    rw [one_smul, map_sub, map_sub, map_sub, sub_eq_zero, ← π.ρ_mul (b m), hz, π.ρ_mul (u z),
      ← π.ρ_mul, a_pow_u, π.ρ_mul]
    exact π.avg_ρ (compact_I K) (u_mem hk) _

theorem Fixed.eq_zero_of_jacquet {x : π}
    (hx : Fixed π.ρ x) (hj : j π x = 0) : x = 0 := by
  obtain ⟨k, hk⟩ := (eventually_zero hj).exists
  apply hx.eq_zero_pow k
  rw [U_pow hx, hk, smul_zero]

private lemma fixed_diff {x y : π} (hx : Fixed π.ρ x) (hy : Fixed π.ρ y)
    (z : ℂ) : Fixed π.ρ (x - z • y) := by
  intro g hg
  rw [map_sub, map_smul, hx _ hg, hy _ hg]

/-- To establish the quadratic relation it suffices to work on normalized Jacquet,
diagonal action at a uniformizer on the first coordinate. -/
theorem quad_of_jacquet (π : SmRep G)
    (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ z, (J π).ρ (d ϖ 1) ((J π).ρ (d ϖ 1) z - x • z) =
      y • ((J π).ρ (d ϖ 1) z - x • z)) :
    Quad π.ρ := by
  let c := jScalar K
  refine ⟨c * x, c * y, by simp [hx, c, norm_jScalar], by simp [hy, c, norm_jScalar], ?_⟩
  intro v hv
  let w := U π.ρ v - (c * x) • v
  have hw : Fixed π.ρ w := fixed_diff hv.apply_U hv _
  apply sub_eq_zero.mp
  apply (fixed_diff hw.apply_U hw (c * y)).eq_zero_of_jacquet
  have hw' : j π w = c • ((J π).ρ (d ϖ 1) (j π v) - x • j π v) := by
    unfold w
    rw [map_sub, jacquetProj_U, map_smul, mul_smul, smul_sub]
  rw [map_sub, jacquetProj_U, map_smul, hw', map_smul, h, mul_smul, smul_comm y c, sub_self]

lemma quad_of_subsingleton (π : SmRep G) (hs : Subsingleton (J π)) : Quad π.ρ :=
  quad_of_jacquet π 1 1 norm_one norm_one (fun _ => Subsingleton.elim ..)

lemma quad_of_sm (π : HilbRep G) (h : Quad π.sm.ρ) : Quad π.rep := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  intro v hv
  have hs : v ∈ π.smSub := by
    rw [π.mem_smSub]
    filter_upwards [(open_I K).mem_nhds (I K).one_mem] with g hg
    exact hv g hg
  let w : π.sm := ⟨v, hs⟩
  have hw : Fixed π.sm.ρ w := fun g hg => π.smVal_injective (hv g hg)
  have h := congrArg π.smVal (h w hw)
  simpa only [map_sub, map_smul, map_U π.smVal (ρ' := π.rep) π.smVal_ρ] using! h

end OAI.NumberTheory.Langlands.Iw2
