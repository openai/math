module

public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Focus
public import OAI.NumberTheory.Langlands.ED.LocalAPI
import OAI.NumberTheory.Langlands.ED.Scalar.Efficiency

/-!
# Spread at the doubly scaled widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED ArithmeticIntersections Arith Filter Topology

variable {R : Arith}
  {d : Type} [Fintype d] {s : Scalar R}

lemma grows_fst : Tendsto Prod.fst grows atTop := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S h
  exact eventually_curry_iff.mpr (Eventually.mono h fun _ hx => Eventually.of_forall fun _ => hx)

lemma grows_pos : ∀ᶠ p in grows, 0 < p.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => eventually_gt_atTop 0)

lemma grows_zero (a : ℕ → ℝ) : Tendsto (fun p => a p.1 / p.2^2) grows (𝓝 0) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro S h
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun i => ?_
  have k : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact ((tendsto_const_nhds (x := a i)).div_atTop k).eventually h

section
variable [DecidableEq d]
open Matrix

private lemma pull (n : ℕ) (W : Width d) :
    W.pull (n • (1 : Matrix d d GaussRat)) = scale n W := by
  rw [scale, pow_two, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  apply Subtype.ext
  change (n • (1 : Matrix d d GaussRat))ᴴ * _ * _ = n • n • W.val
  rw [conjTranspose_smul, smul_mul, Matrix.mul_smul]
  simp

private lemma phase_row (n : ℕ) (x : d → ℂ) :
    rowAct (n • (1 : Matrix d d GaussRat)) x = (n : ℂ) • x := by
  change x ᵥ* (GaussRat.toComplex.mapMatrix _) = _
  rw [map_nsmul, map_one, vecMul_smul, vecMul_one, Nat.cast_smul_eq_nsmul]

variable [Division] [Division.Laws] [PencilExtension.{0}]

private lemma spread_gram [Compatible R] (hs : s.Valid) {A : Diagram d R.B}
    (h : s.Horizontal A) (x : d → ℂ) {n : ℕ} (hn : 0 < n) :
    let A' := A.subst (n • (1 : Matrix d d GaussRat))
    (gram A' x x).re / n ^ 2 = (gram A x x).re ∧
    ‖s.vec A' x‖^2 / n ^ 2 = ‖s.vec A x‖^2 := by
  dsimp only
  rw [h.vec_subst hs, h.gram_subst hs, phase_row, h.gram_smul_left hs, h.gram_smul_right hs,
    map_natCast, map_smul, norm_smul, Complex.norm_natCast]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  constructor <;> field_simp

theorem spread_scale [Concentration] [Compatible R] (hs : s.Valid)
    {A : ℕ → Diagram d R.B} (h : ∀ i, s.Horizontal (A i))
    (hg : ∀ x, ∃ l, Tendsto (fun i => (gram (A i) x x).re) atTop (𝓝 l) ∧
      Tendsto (fun i => ‖s.vec (A i) x‖^2) atTop (𝓝 l))
    (W : Width d) :
    Tendsto (fun p => spread (A p.1 (scale p.2 W)) / p.2^2) grows (𝓝 0) := by
  let a (p : ℕ × ℕ) := (A p.1).subst (p.2 • (1 : Matrix d d GaussRat))
  have ap p w : a p w = A p.1 (scale p.2 w) := congrArg (A p.1) (pull ..)
  simp_rw [← ap, div_eq_inv_mul]
  refine Concentration.tendsto_spread (fun _ => s) a _ ?_ ?_ ?_ W
  · exact Eventually.of_forall fun p => ⟨hs, (h _).subst hs _, by positivity⟩
  · simp_rw [ap, scale, smul_zero, ← div_eq_inv_mul]
    exact grows_zero (fun i => spread (A i 0))
  · intro _ x
    obtain ⟨l,g,v⟩ := hg x
    have g' : Tendsto (fun p => ((p.2 : ℝ)^2)⁻¹ * (gram (a p) x x).re) grows (𝓝 l) :=
      (g.comp grows_fst).congr' <| grows_pos.mono fun p hp => by
        dsimp only [Function.comp_apply]
        rw [← div_eq_inv_mul]
        exact (spread_gram hs (h _) x hp).1.symm
    have v' : Tendsto (fun p => ((p.2 : ℝ)^2)⁻¹ * ‖s.vec (a p) x‖^2) grows (𝓝 l) :=
      (v.comp grows_fst).congr' <| grows_pos.mono fun p hp => by
        dsimp only [Function.comp_apply]
        rw [← div_eq_inv_mul]
        exact (spread_gram hs (h _) x hp).2.symm
    refine ⟨⟨_,g'.eventually (ge_mem_nhds (lt_add_one l))⟩, ?_⟩
    simpa only [sub_self, mul_sub] using g'.sub v'

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
