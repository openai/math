module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.RepresentationTheory.Langlands.SCusp.DepthZero
public import OAI.NumberTheory.Langlands.LocalChar.Finite
import OAI.RepresentationTheory.Langlands.SCusp.Support
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.Topology.Langlands.TotallyDisconnected
import OAI.NumberTheory.Langlands.MGL.Cartan
import OAI.NumberTheory.Langlands.CongruenceBlocks
import OAI.NumberTheory.Langlands.SmRep.AvgBasic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Selftwists: support criterion, and application at depth zero
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

/-- Conclusion of loc:selftwist. -/
@[expose] def HasTwist (σ : UPCusp K) : Prop :=
  ∃ χ : LocalChar K, χ.IsUnitary ∧ χ.Unramified ∧ χ ≠ 1 ∧ σ.twist χ = σ

/-- Divisibility on the support produces a nontrivial selftwist. -/
theorem HasTwist.of_support (σ : UPCusp K) (v : σ.rep)
    (l : σ.rep →ₗ[ℂ] ℂ) (hl : l v ≠ 0) {d : ℕ} (hd : 1 < d)
    (h : ∀ g, l (σ.rep.ρ g v) ≠ 0 → (d : ℤ) ∣ ordInt (det g : K)) :
    HasTwist σ := by
  have hd₀ : d ≠ 0 := by omega
  let z : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / d))
  have hz : IsPrimitiveRoot (z : ℂ) d := Complex.isPrimitiveRoot_exp _ hd₀
  have hp : z ^ d = 1 := Units.ext hz.pow_eq_one
  let χ := LocalChar.unram K z
  have hu : χ.IsUnitary := by
    intro x
    rw [LocalChar.unram_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hz.norm'_eq_one hd₀,
      one_zpow]
  refine ⟨χ, hu, LocalChar.unramified_unram K z, ?_, ?_⟩
  · intro he
    have : z = χ (uniformizer K) := (LocalChar.unram_uniformizer ..).symm
    rw [he] at this
    exact hz.ne_one hd (congrArg Units.val this)
  · have he : (σ.rep.detTwist χ).IsIso σ.rep := by
      apply twist_of_support σ.irred (detChar χ) l v hl
      intro g hg
      change LocalChar.unram K z (det g) = 1
      obtain ⟨a,ha⟩ := h g hg
      rw [LocalChar.unram_apply, ha, zpow_mul, zpow_natCast, hp, one_zpow]
    apply UPCusp.ext
    rw [σ.toIrr_twist hu, Irr.twist, Irr.ofRep_congr he, Irr.ofRep_rep]

namespace Cube

variable {π : SmRep (MGL n K)}
local notation "Fix" => π.fixed (congrK n K 1)

private lemma fixed {v : π} (hv : v ∈ Fix)
    {k : MGL n K} (hk : k ∈ maxK n K) : π.ρ k v ∈ Fix := by
  intro g hg
  have he := hv _ (conj_mem_congrK ((maxK n K).inv_mem hk) hg)
  rw [← π.ρ_mul, ← mul_inv_cancel_left k (g*k), π.ρ_mul]
  rw [inv_inv, mul_assoc] at he
  rw [he]

/-- Cannot be nonzero on a Cartan coset having a strict gap across that cut. -/
private lemma vanishes [DepthZero] (hc : Cuspidal π) {v : π} (hv : v ∈ Fix)
    (l : π →ₗ[ℂ] ℂ) (hl : ∀ g ∈ congrK n K 1, ∀ w, l (π.ρ g w) = l w)
    (k k' : maxK n K) (a : Fin n → Kˣ)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (h : r+s=n)
    (ha : ∀ i j, (Blocks.bin r s h).idx i < (Blocks.bin r s h).idx j →
      ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ * ‖(a j : K)‖) :
    l (π.ρ (k.val * diag a * k'.val) v) = 0 := by
  let b := Blocks.bin r s h
  let N := b.unipotent K ⊓ maxK n K
  have hN : IsCompact (N : Set (MGL n K)) :=
    (isCompact_maxK n K).inter_left b.isClosed_unipotent
  let w := π.ρ k'.val v
  have hw : w ∈ Fix := fixed hv k'.prop
  have hf : π.avg N w ∈ Fix := by
    have mq (x) : (Fix).mkQ x = 0 ↔ x ∈ Fix := Submodule.Quotient.mk_eq_zero _
    apply (mq _).mp
    rw [π.test_avg hN _ w, (mq _).mpr hw]
    intro u hu
    rw [(mq _).mpr (fixed hw hu.2), (mq _).mpr hw]
  have hz := DepthZero.vanishing r s h hr hs hc hf (π.avg_mem hN w)
  rw [π.ρ_mul]
  let g := k.val * diag a
  change (l.comp (π.ρ g)) w = 0
  rw [← π.test_avg hN (l.comp (π.ρ g)) w, hz, map_zero]
  intro u hu
  have h0 : u ∈ congrK n K 0 := by simpa using hu.2
  have hm := b.contract_unipotent (l := 1) (a := a) hu.1 h0 (by simpa using ha)
  have hm' : g * u * g⁻¹ ∈ congrK n K 1 := by
    simpa [g,mul_assoc] using conj_mem_congrK k.prop hm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← π.ρ_mul,
    ← inv_mul_cancel_right (g*u) g, π.ρ_mul, hl _ hm']

private lemma ord_det (k : maxK n K) : ordInt (det k.val : K) = 0 := by
  apply WithTop.coe_inj.mp
  rw [coe_ordInt (det k.val).ne_zero, WithTop.coe_zero, ord_eq_zero]
  exact norm_det_of_mem_maxK k.prop

private lemma dvd [DepthZero] (hn : 0 < n) (hc : Cuspidal π)
    {v : π} (hv : v ∈ Fix)
    (l : π →ₗ[ℂ] ℂ) (hl : ∀ g ∈ congrK n K 1, ∀ w, l (π.ρ g w) = l w)
    (g) (hne : l (π.ρ g v) ≠ 0) : (n : ℤ) ∣ ordInt (det g : K) := by
  obtain ⟨k,k',a,ha,rfl⟩ := cartan g
  have : NeZero n := ⟨hn.ne'⟩
  have c (i) : a i = a 0 := by
    by_contra h
    let S := Finset.univ.filter (fun j => a j ≠ a 0)
    have hm (i) : i ∈ S ↔ a i ≠ a 0 := by simp [S]
    let j := S.min' ⟨i,(hm i).mpr h⟩
    have hj := (hm j).mp (S.min'_mem _)
    have hp : 0 < j.val := Nat.pos_of_ne_zero (fun hh => hj (congrArg _ (Fin.ext hh)))
    apply hne
    apply vanishes hc hv l hl k k' _ hp (show 0 < n-j.val by omega) (by omega)
    intro u w huw
    obtain ⟨hu,hw⟩ := Bool.lt_iff.mp huw
    have hu : u < j := (Blocks.idx_bin_eq_false _ _).mp hu
    have hw : j ≤ w := (Blocks.idx_bin_eq_true _ _).mp hw
    have eu : a u = a 0 :=
      Classical.byContradiction fun hall => hu.not_ge (S.min'_le u ((hm u).mpr hall))
    have lt : a w < a u := by
      rw [eu]
      exact (ha hw).trans_lt ((ha (Fin.zero_le j)).lt_of_ne hj)
    have hq := norm_pos_iff.mpr (uniformizer K).ne_zero
    simpa [zpow_add₀ hq.ne'] using zpow_right_anti₀ hq (norm_uniformizer_lt_one K).le
      (show 1 + a w ≤ a u by omega)
  rw [map_mul, Units.val_mul, ordInt_mul (Units.ne_zero _) (Units.ne_zero _), ord_det k',
    add_zero, map_mul, Units.val_mul, ordInt_mul (Units.ne_zero _) (Units.ne_zero _),
    ord_det k, zero_add, det_diag]
  rw [show (fun i => uniformizer K ^ a i) = fun _ => uniformizer K ^ a 0
    from funext fun i => by rw [c i]]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val,
    ← zpow_natCast, ordInt_zpow]
  exact dvd_mul_right _ _

end Cube

/-- At depth zero, no assumptions on conductor needed. -/
theorem HasTwist.of_depth_zero [DepthZero] (σ : UPCusp K) (hn : 1 < σ.rank)
    (v : σ.rep) (hv : v ∈ σ.rep.fixed (congrK σ.rank K 1)) (hne : v ≠ 0) :
    HasTwist σ := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
  have hc := isCompact_congrK σ.rank K 1
  refine .of_support σ v (l.comp (σ.rep.avg (congrK σ.rank K 1))) ?_ hn
    (Cube.dvd σ.pos σ.cuspidal hv _ ?_)
  · rwa [LinearMap.comp_apply, σ.rep.avg_fixed hc hv]
  · intro g hg w
    rw [LinearMap.comp_apply, σ.rep.avg_ρ hc hg]
    rfl

end OAI.RepresentationTheory.Langlands.SCusp
