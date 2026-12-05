module

public import OAI.Yamabe.Manifolds.TorusSpectrum
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Differentiate.Attributes
import OAI.Yamabe.Manifolds.SmoothVariants
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Differentiation on the circle and the torus
-/

noncomputable section
namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1]
  {s : Set X} {x : X}
  {ι : Type*} [Fintype ι]

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : X → F}

private lemma diffWithin_torusAdd (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) :
    diffWithin (fun y => f y + g y) s x = diffWithin f s x + diffWithin g s x :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx) (hf.hasFDerivWithinAt_inChart.add hg.hasFDerivWithinAt_inChart)

private lemma diffWithin_torusNeg (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) :
    diffWithin (fun y => - f y) s x = - diffWithin f s x :=
  diffWithin_eq (hs.uniqueDiffWithinLeaf hx) hf.hasFDerivWithinAt_inChart.neg

end

public section

section
variable {f g : X → UnitAddCircle}

@[aos A]
lemma diffWithin_coe_circle_comp {f : X → ℝ}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) :
    diffWithin (fun y => (f y : UnitAddCircle)) s x = diffWithin f s x := by
  exact (diffWithin_comp_smoothAt hx hs (smooth_coe_circle _) hf).trans (by rw [diff_coe_circle]; rfl)

@[dy]
lemma diffWithin_coe_circle_comp_apply {f : X → ℝ}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    diffWithin (fun y => (f y : UnitAddCircle)) s x v = diffWithin f s x v := by
  rw [diffWithin_coe_circle_comp hx hs hf]

@[aos A]
lemma diffWithin_circleLog_comp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (h : ‖f x‖ < 1/2) :
    diffWithin (fun y => circleLog (f y)) s x = diffWithin f s x := by
  exact (diffWithin_comp_smoothAt hx hs (smoothAt_circleLog h) hf).trans (by rw [diff_circleLog h]; rfl)

@[dy]
lemma diffWithin_circleLog_comp_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (h : ‖f x‖ < 1/2) (v : E) :
    diffWithin (fun y => circleLog (f y)) s x v = diffWithin f s x v := by
  rw [diffWithin_circleLog_comp hx hs hf h]

@[aos A]
lemma diffWithin_add_circle (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf' : SmoothWithin 1 f s x) (hg' : SmoothWithin 1 g s x) :
    diffWithin (fun y => f y + g y) s x = diffWithin f s x + diffWithin g s x := by
  obtain ⟨f, hf, rfl⟩ := hf'.lift_circle
  obtain ⟨g, hg, rfl⟩ := hg'.lift_circle
  simp_rw [← AddCircle.coe_add]
  have hab : SmoothWithin 1 (fun y => f y + g y) s x :=
    (Smooth.of_contDiff (contDiff_fst.add contDiff_snd)).comp_smoothWithin (hf.prodMk hg)
  rw [diffWithin_coe_circle_comp hx hs hab,
    diffWithin_coe_circle_comp hx hs hf, diffWithin_coe_circle_comp hx hs hg]
  exact diffWithin_torusAdd hx hs hf hg

@[dy]
lemma diffWithin_add_circle_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : E) :
    diffWithin (fun y => f y + g y) s x v = diffWithin f s x v + diffWithin g s x v := by
  rw [diffWithin_add_circle hx hs hf hg]
  rfl

@[aos A]
lemma diffWithin_neg_circle (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf' : SmoothWithin 1 f s x) :
    diffWithin (fun y => - f y) s x = - diffWithin f s x := by
  obtain ⟨f, hf, rfl⟩ := hf'.lift_circle
  simp_rw [← AddCircle.coe_neg]
  have hn : SmoothWithin 1 (fun y => - f y) s x :=
    (Smooth.of_contDiff contDiff_id.neg).comp_smoothWithin hf
  rw [diffWithin_coe_circle_comp hx hs hn, diffWithin_coe_circle_comp hx hs hf]
  exact diffWithin_torusNeg hx hs hf

@[dy]
lemma diffWithin_neg_circle_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    diffWithin (fun y => - f y) s x v = - diffWithin f s x v := by
  rw [diffWithin_neg_circle hx hs hf]
  rfl

@[aos A]
lemma diffWithin_sub_circle (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) :
    diffWithin (fun y => f y - g y) s x = diffWithin f s x - diffWithin g s x := by
  simp_rw [sub_eq_add_neg]
  rw [diffWithin_add_circle hx hs hf hg.neg_circle, diffWithin_neg_circle hx hs hg]

@[dy]
lemma diffWithin_sub_circle_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : E) :
    diffWithin (fun y => f y - g y) s x v = diffWithin f s x v - diffWithin g s x v := by
  rw [diffWithin_sub_circle hx hs hf hg]
  rfl

@[aos A]
lemma diffWithin_zsmul_circle (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (n : ℤ) :
    diffWithin (fun y => n • f y) s x = n • diffWithin f s x := by
  induction n using Int.induction_on with
  | zero => simp [diffWithin_const]
  | succ n ih =>
    simp_rw [add_smul, one_smul]
    rw [diffWithin_add_circle hx hs (hf.zsmul_circle _) hf, ih]
  | pred n ih =>
    simp_rw [sub_smul, one_smul]
    rw [diffWithin_sub_circle hx hs (hf.zsmul_circle _) hf, ih]

@[dy]
lemma diffWithin_zsmul_circle_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (n : ℤ) (v : E) :
    diffWithin (fun y => n • f y) s x v = n • diffWithin f s x v := by
  rw [diffWithin_zsmul_circle hx hs hf _]
  rfl

@[aos A]
lemma diffWithin_sum_circle {α : Type*} {t : Finset α} {f : α → X → UnitAddCircle}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i ∈ t, SmoothWithin 1 (f i) s x) :
    diffWithin (fun y => ∑ i ∈ t, f i y) s x = ∑ i ∈ t, diffWithin (f i) s x := by
  classical
  induction t using Finset.induction with
  | empty => simp [diffWithin_const]
  | @insert i t hi ih =>
    have ht j (hj : j ∈ t) := hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [diffWithin_add_circle hx hs (hf i (by simp)) (SmoothWithin.sum_circle t ht), ih ht]

@[dy]
lemma diffWithin_sum_circle_apply {α : Type*} {t : Finset α} {f : α → X → UnitAddCircle}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i ∈ t, SmoothWithin 1 (f i) s x) (v : E) :
    diffWithin (fun y => ∑ i ∈ t, f i y) s x v = ∑ i ∈ t, diffWithin (f i) s x v := by
  rw [diffWithin_sum_circle hx hs hf]
  simp

end

section
variable [RegularModel (UnitAddTorus ι) 1] {f g : X → UnitAddTorus ι}

@[aos A]
lemma diffWithin_torusQuotient_comp {f : X → ι → ℝ}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) :
    diffWithin (fun y => (torusQuotient (f y) : UnitAddTorus ι)) s x = diffWithin f s x := by
  exact (diffWithin_comp_smoothAt hx hs (smooth_torusQuotient _) hf).trans (by rw [diff_torusQuotient]; rfl)

@[dy]
lemma diffWithin_torusQuotient_comp_apply {f : X → ι → ℝ}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    diffWithin (fun y => (torusQuotient (f y) : UnitAddTorus ι)) s x v = diffWithin f s x v := by
  rw [diffWithin_torusQuotient_comp hx hs hf]

@[aos A]
lemma diffWithin_torusLog_comp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (h : ‖f x‖ < 1/2) :
    diffWithin (fun y => torusLog (f y)) s x = diffWithin f s x := by
  exact (diffWithin_comp_smoothAt hx hs (smoothAt_torusLog h) hf).trans (by rw [diff_torusLog h]; rfl)

@[dy]
lemma diffWithin_torusLog_comp_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (h : ‖f x‖ < 1/2) (v : E) :
    diffWithin (fun y => torusLog (f y)) s x v = diffWithin f s x v := by
  rw [diffWithin_torusLog_comp hx hs hf h]

@[aos A]
lemma diffWithin_add_torus (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf' : SmoothWithin 1 f s x) (hg' : SmoothWithin 1 g s x) :
    diffWithin (fun y => f y + g y) s x = diffWithin f s x + diffWithin g s x := by
  obtain ⟨f, hf, rfl⟩ := hf'.lift_torus
  obtain ⟨g, hg, rfl⟩ := hg'.lift_torus
  simp_rw [← torusQuotient_add]
  have hab : SmoothWithin 1 (fun y => f y + g y) s x :=
    (Smooth.of_contDiff (contDiff_fst.add contDiff_snd)).comp_smoothWithin (hf.prodMk hg)
  rw [diffWithin_torusQuotient_comp hx hs hab,
    diffWithin_torusQuotient_comp hx hs hf, diffWithin_torusQuotient_comp hx hs hg]
  exact diffWithin_torusAdd hx hs hf hg

@[dy]
lemma diffWithin_add_torus_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : E) :
    diffWithin (fun y => f y + g y) s x v = diffWithin f s x v + diffWithin g s x v := by
  rw [diffWithin_add_torus hx hs hf hg]
  rfl

@[aos A]
lemma diffWithin_neg_torus (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf' : SmoothWithin 1 f s x) :
    diffWithin (fun y => - f y) s x = - diffWithin f s x := by
  obtain ⟨f, hf, rfl⟩ := hf'.lift_torus
  simp_rw [← torusQuotient_neg]
  have hn : SmoothWithin 1 (fun y => - f y) s x :=
    (Smooth.of_contDiff contDiff_id.neg).comp_smoothWithin hf
  rw [diffWithin_torusQuotient_comp hx hs hn, diffWithin_torusQuotient_comp hx hs hf]
  exact diffWithin_torusNeg hx hs hf

@[dy]
lemma diffWithin_neg_torus_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : E) :
    diffWithin (fun y => - f y) s x v = - diffWithin f s x v := by
  rw [diffWithin_neg_torus hx hs hf]
  rfl

@[aos A]
lemma diffWithin_sub_torus (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) :
    diffWithin (fun y => f y - g y) s x = diffWithin f s x - diffWithin g s x := by
  simp_rw [sub_eq_add_neg]
  rw [diffWithin_add_torus hx hs hf hg.neg_torus, diffWithin_neg_torus hx hs hg]

@[dy]
lemma diffWithin_sub_torus_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x) (v : E) :
    diffWithin (fun y => f y - g y) s x v = diffWithin f s x v - diffWithin g s x v := by
  rw [diffWithin_sub_torus hx hs hf hg]
  rfl

@[aos A]
lemma diffWithin_zsmul_torus (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (n : ℤ) :
    diffWithin (fun y => n • f y) s x = n • diffWithin f s x := by
  induction n using Int.induction_on with
  | zero => simp [diffWithin_const]
  | succ n ih =>
    simp_rw [add_smul, one_smul]
    rw [diffWithin_add_torus hx hs (hf.zsmul_torus _) hf, ih]
  | pred n ih =>
    simp_rw [sub_smul, one_smul]
    rw [diffWithin_sub_torus hx hs (hf.zsmul_torus _) hf, ih]

@[dy]
lemma diffWithin_zsmul_torus_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (n : ℤ) (v : E) :
    diffWithin (fun y => n • f y) s x v = n • diffWithin f s x v := by
  rw [diffWithin_zsmul_torus hx hs hf _]
  rfl

@[aos A]
lemma diffWithin_sum_torus {α : Type*} {t : Finset α} {f : α → X → UnitAddTorus ι}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i ∈ t, SmoothWithin 1 (f i) s x) :
    diffWithin (fun y => ∑ i ∈ t, f i y) s x = ∑ i ∈ t, diffWithin (f i) s x := by
  classical
  induction t using Finset.induction with
  | empty => simp [diffWithin_const]
  | @insert i t hi ih =>
    have ht j (hj : j ∈ t) := hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [diffWithin_add_torus hx hs (hf i (by simp)) (SmoothWithin.sum_torus t ht), ih ht]

@[dy]
lemma diffWithin_sum_torus_apply {α : Type*} {t : Finset α} {f : α → X → UnitAddTorus ι}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i ∈ t, SmoothWithin 1 (f i) s x) (v : E) :
    diffWithin (fun y => ∑ i ∈ t, f i y) s x v = ∑ i ∈ t, diffWithin (f i) s x v := by
  rw [diffWithin_sum_torus hx hs hf]
  simp

end

open scoped Real

@[dy, aos A]
lemma diffWithin_toCircle_comp {f : X → UnitAddCircle}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (v : E) :
    diffWithin (fun y => (AddCircle.toCircle (f y) : ℂ)) s x v =
      AddCircle.toCircle (f x) * (2 * π * Complex.I) * (diffWithin f s x v : ℂ) := by
  exact (DFunLike.congr_fun (diffWithin_comp_smoothAt hx hs smooth_toCircle.smoothAt hf) v).trans
    (diff_toCircle _ _)

end
end Yamabe.Manifolds

end

end OAI
