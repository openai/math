module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace OAI

/-!
# The real two-slot coefficient space for ± Hartley Fourier frequencies

`CoefficientPair.J` is the positive quarter turn, `CoefficientPair.swap` exchanges slots.
-/

public noncomputable section

namespace Yamabe.Sobolev

abbrev CoefficientPair (E : Type*) := WithLp 2 (E × E)

namespace CoefficientPair

variable {E F : Type*}

@[expose] def mk (x y : E) : CoefficientPair E := WithLp.toLp 2 (x, y)

@[simp] theorem fst_mk (x y : E) : (mk x y).fst = x := rfl
@[simp] theorem snd_mk (x y : E) : (mk x y).snd = y := rfl
@[simp] theorem mk_fst_snd (v : CoefficientPair E) : mk v.fst v.snd = v := rfl

theorem ext {v w : CoefficientPair E} (h : v.fst = w.fst) (h' : v.snd = w.snd) : v = w :=
  (mk_fst_snd v).symm.trans ((congrArg₂ mk h h').trans (mk_fst_snd w))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def lift (A B : E →L[ℝ] F) : E →L[ℝ] CoefficientPair F :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm : (F × F) →L[ℝ] CoefficientPair F) ∘L A.prod B

@[simp] theorem lift_apply (A B : E →L[ℝ] F) (x : E) :
    lift A B x = mk (A x) (B x) := by rfl

def swap : CoefficientPair E →L[ℝ] CoefficientPair E :=
  lift (WithLp.sndL 2 ℝ E E) (WithLp.fstL 2 ℝ E E)

@[simp] theorem fst_swap (v : CoefficientPair E) : (swap v).fst = v.snd := by rfl
@[simp] theorem snd_swap (v : CoefficientPair E) : (swap v).snd = v.fst := by rfl
@[simp] theorem swap_swap (v : CoefficientPair E) : swap (swap v) = v := by rfl

@[simp] theorem norm_swap (v : CoefficientPair E) : ‖swap v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [WithLp.prod_norm_sq_eq_of_L2, add_comm]

def J : CoefficientPair E →L[ℝ] CoefficientPair E :=
  lift (-WithLp.sndL 2 ℝ E E) (WithLp.fstL 2 ℝ E E)

@[simp] theorem fst_J (v : CoefficientPair E) : (J v).fst = -v.snd := by rfl
@[simp] theorem snd_J (v : CoefficientPair E) : (J v).snd = v.fst := by rfl
@[simp] theorem J_J (v : CoefficientPair E) : J (J v) = -v := by rfl

theorem J_swap (v : CoefficientPair E) : J (swap v) = -swap (J v) := by
  apply ext <;> simp

@[simp] theorem norm_J (v : CoefficientPair E) : ‖J v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [WithLp.prod_norm_sq_eq_of_L2, add_comm]

open ContinuousLinearMap in
def map : (E →L[ℝ] F) →L[ℝ] CoefficientPair E →L[ℝ] CoefficientPair F :=
  let pre := (compL ℝ (CoefficientPair E) E F).flip
  compL ℝ (CoefficientPair E) _ (CoefficientPair F) (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap ∘L
    (prodL ℝ).toContinuousLinearMap ∘L
    (pre (WithLp.fstL 2 ℝ E E)).prod (pre (WithLp.sndL 2 ℝ E E))

@[simp] theorem fst_map (A : E →L[ℝ] F) (v : CoefficientPair E) : (map A v).fst = A v.fst := by rfl
@[simp] theorem snd_map (A : E →L[ℝ] F) (v : CoefficientPair E) : (map A v).snd = A v.snd := by rfl

theorem map_swap (A : E →L[ℝ] F) (v : CoefficientPair E) : map A (swap v) = swap (map A v) := by
  apply ext <;> simp

theorem map_J (A : E →L[ℝ] F) (v : CoefficientPair E) : map A (J v) = J (map A v) := by
  apply ext <;> simp

@[simp] theorem norm_map (A : E →L[ℝ] F) : ‖map A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      fst_map, snd_map, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [fst_map, fst_mk, show ‖mk x 0‖ = ‖x‖ from WithLp.norm_toLp_fst ..] using
      (WithLp.norm_fst_le F _).trans ((map A).le_opNorm (mk x 0))

end CoefficientPair
end Yamabe.Sobolev

end

end OAI
