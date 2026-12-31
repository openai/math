module

public import OAI.NumberTheory.Langlands.LawGrade
import OAI.NumberTheory.Langlands.NFlag.ArrayDisp
import Mathlib.Data.Prod.Lex

/-!
# Switching variance

Grade the switching experiment along both indices. Variation of
head traces costs quadratic switching energy.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.NFlag

open Finset

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {n : ℕ} (F G : NFlag n L)

theorem d1_le (k : ℕ) (h : ∀ j, F.ge (j+k) ≤ G.ge j) :
    F.d1 G ≤ G.tr - F.tr + mass (⊤ : L) * (2*k) := by
  rw [← eval_abs_sub, ← eval_score F G, ← eval_score G F, eval_comm G,
    ← eval_const F G, ← eval_sub, ← eval_add]
  refine eval_mono_cell _ _ fun i _ j _ p => ?_
  have h₁ : (i : ℝ) ≤ j+k := by exact_mod_cast F.score_le G k h i j p
  exact abs_le.mpr ⟨by linarith only [show (0:ℝ) ≤ k by positivity], by linarith only [h₁]⟩

theorem tr_sub_le_d1 : F.tr - G.tr ≤ F.d1 G := by
  rw [← eval_abs_sub, ← eval_score F G, ← eval_score G F, eval_comm G, ← eval_sub]
  exact eval_mono_cell _ _ fun _ _ _ _ _ => le_abs_self _

theorem abs_tr_sub_le_d1 : |F.tr - G.tr| ≤ F.d1 G :=
  abs_sub_le_iff.mpr ⟨tr_sub_le_d1 .., (tr_sub_le_d1 ..).trans_eq (d1_comm ..)⟩

theorem d1_of_le (h : ∀ i, F.ge i ≤ G.ge i) :
    F.d1 G = G.tr - F.tr :=
  le_antisymm (by simpa using d1_le F G 0 h) ((G.tr_sub_le_d1 F).trans_eq (d1_comm ..))

end

variable {A : Ac} [Abel A] {P : A} {n : ℕ}
  {I J K : Type*}

theorem head_tile [Finite I] [Finite J] [Finite K]
    (F : NFlag n (Sb (copies I P))) (e : K ≃ J × I)
    (o : LinearOrder I) (p : LinearOrder K)
    (mono : ∀ j : J, StrictMono (fun i => e.symm (j,i)))
    (k : K) :
    (F.tile e).head p k = F.head o (e k).2 := by
  classical
  obtain ⟨⟨j,i⟩,rfl⟩ := e.symm.surjective k
  simp only [Equiv.apply_symm_apply]
  ext t x
  rw [ge_head, ge_head, ge_tile, Sb.mem_head_iff_tuple, Sb.mem_head_iff_tuple]
  simp only [Sb.mem_tile]

  constructor
  · rintro ⟨y,hy,hs,rfl⟩
    exact ⟨_, hy j, fun _ hi => hs _ (mono j hi), rfl⟩
  · rintro ⟨y,hy,hs,rfl⟩
    refine ⟨fun k => if (e k).1 = j then y (e k).2 else 0, ?_, ?_, by simp⟩
    · intro j'
      by_cases h : j'=j
      · simpa [h]
      · simp [h]
    · intro k h
      dsimp only
      split
      next hk =>
        apply hs
        apply (mono j).lt_iff_lt.mp
        rw [← hk, Prod.mk.eta, Equiv.symm_apply_apply]
        exact (by rwa [hk])
      · rfl

variable [Measured A] [Fintype I]
  (F : NFlag n (Sb (copies I P)))

theorem len_copies : len A (copies I P) = Fintype.card I * len A P := by
  simp [copies, Length.apply_bipro]

theorem switch_variance (o : LinearOrder I) :
    ∑ i : I × I, ((F.head o i.1).tr - (F.head o i.2).tr)^2 ≤ len A P * F.switchCost := by
  let p : LinearOrder (I × I) := LinearOrder.lift' toLex toLex.injective
  have gr := cost_grade_le (F.replicate I) p F.other
  have hr (i) : (F.replicate I).head p i = F.head o i.2 := by
    refine head_tile F (Equiv.refl _) o p (fun j _ _ h => ?_) i
    exact Prod.Lex.right _ h
  have ho (i) : F.other.head p i = F.head o i.1 := by
    rw [show F.other = F.tile (Equiv.prodComm ..) by
      ext : 1; apply Sb.ext_tuple; simp [other]]
    refine head_tile F (Equiv.prodComm ..) o p (fun j _ _ h => ?_) i
    exact Prod.Lex.left _ _ h

  refine le_trans ?_ (mul_le_mul_of_nonneg_left gr ((len A).nonneg P))
  rw [cost_comm, grade, grade, cost_direct, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [hr, ho, ← mass_sb_top]
  exact le_trans (sq_le_sq.mpr ((abs_tr_sub_le_d1 ..).trans (le_abs_self _))) (d1_sq_le ..)

-- Convenient linear test version.
theorem covariance_bound [Nonempty I] (hp : 0 < len A P) (o : LinearOrder I)
    (v : I → ℝ) (hv : ∑ i, v i = 0) {m : ℝ} (hm : 0 ≤ m)
    (hv2 : ∑ i, v i ^ 2 ≤ Fintype.card I * m ^ 2) :
    ∑ i, (F.head o i).tr * v i ≤ m * Fintype.card I * len A P * F.switchRms := by
  let f (i : I × I) := (F.head o i.1).tr - (F.head o i.2).tr
  let w (i : I × I) := v i.1
  have fw : ∑ i, f i * w i = Fintype.card I * ∑ i, (F.head o i).tr * v i := by
    simp_rw [Fintype.sum_prod_type, f,w, sub_mul, sum_sub_distrib,
      ← sum_mul, ← mul_sum, hv]
    simp [mul_assoc, mul_sum]
  have ww : ∑ i, w i ^ 2 ≤ (Fintype.card I : ℝ)^2 * m ^ 2 := by
    rw [Fintype.sum_prod_type, sq, mul_assoc]
    simp only [w, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hv2 (by positivity)

  have ci : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have r := F.switchRms_sq
  rw [len_copies, Fintype.card_prod, Nat.cast_mul, eq_div_iff (by positivity)] at r
  have := F.switchRms_nonneg
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card I by positivity)
  rw [← fw]
  apply le_of_sq_le_sq _ (by positivity)
  refine ((sum_mul_sq_le_sq_mul_sq univ f w).trans
    (mul_le_mul (F.switch_variance o) ww (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hp.le F.switchCost_nonneg))).trans_eq ?_
  rw [← r]
  ring

end OAI.NumberTheory.Langlands.NFlag

