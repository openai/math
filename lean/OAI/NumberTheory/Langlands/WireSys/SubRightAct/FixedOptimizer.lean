module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Optimal
public import OAI.NumberTheory.Langlands.WireSys.Action

/-!
# Invariant optimizer

Horizontally, for a tilt invariant under some pure-fiber elements, we may
choose an invariant optimizing cut, since pure-fiber elements preserve degree.
In particular for distance penalty to an invariant cut.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith
open scoped NNReal

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
    {D : R.wires.SubRightAct (TimeGroup G)} {X : R.N}

theorem ScalesDegree.wireDeg_fiber_eval (h : D.ScalesDegree) (g : G)
    {p : R.wires.pred X} (hp : D.sub.mem p) :
    R.wireDeg (D.fiber.eval g p) = R.wireDeg p := by
  change R.wireDeg (D.eval (1, g) p) = _
  have ht : TimeGroup.scale ((1, g) : TimeGroup G) = 1 := Real.exp_zero
  rw [h _ hp, ht, EReal.coe_one, one_mul]

variable [R.Coherent] [D.sub.sys.Complete]

local instance : D.sub.arithModel.R.Coherent := inferInstanceAs R.Coherent

theorem ScalesDegree.exists_fix_payoff (h : D.ScalesDegree) (s : Set G)
    (J : CutTilt (D.sub.sys.pred X)) (x : ℝ)
    (hJ : J.Uses (fun p => (D.fiber.fix s).mem (D.sub.incl p))) :
    ∃ z : R.wires.pred X, (D.fiber.fix s).mem z ∧ R.wireDeg z ≠ ⊥ ∧
      D.sub.arithModel.tiltSup J x =
        (R.ofN X).payoff (D.sub.arithModel.tilt J) x z := by
  let M := D.sub.arithModel
  refine ⟨D.sub.incl (M.optimal J x), ?_, M.d_optimal_ne_bot J x, M.tiltSup_optimal ..⟩
  refine D.fiber.mem_fix.mpr ⟨D.sub.incl_mem _, fun g hg => ?_⟩
  have hd (p : D.sub.sys.pred X) : M.d (D.fiber.action.act g p) = M.d p := by
    have ht := h.wireDeg_fiber_eval g (D.fiber.sub.incl_mem p)
    rw [eval_incl] at ht
    exact ht
  have hu : J.Uses (fun p => D.fiber.action.act g p = p) := by
    intro q hq
    have ht := (D.fiber.mem_fix.mp (hJ q hq)).2 g hg
    exact D.sub.incl.injective ((D.fiber.eval_incl g q.2).symm.trans ht)
  exact (D.fiber.eval_incl g _).trans (congrArg D.sub.incl.app (M.optimal_fix J x _ hd hu))

theorem ScalesDegree.exists_fix_dist (h : D.ScalesDegree)
    {s : Set G} {p : R.wires.pred X} (hp : (D.fiber.fix s).mem p) (x : ℝ≥0) :
    ∃ z : R.wires.pred X, (D.fiber.fix s).mem z ∧ R.wireDeg z ≠ ⊥ ∧
      ∀ q : R.wires.pred X, D.sub.mem q →
        R.wireDeg q - ↑((x : ℝ) * dist p q) ≤ R.wireDeg z - ↑((x : ℝ) * dist p z) := by
  let J : CutTilt (D.sub.sys.pred X) := [(2*x, ⟨p, (D.fiber.mem_fix.mp hp).1⟩)]
  obtain ⟨z, hz, hd, ht⟩ := h.exists_fix_payoff s J x (by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact hp)
  refine ⟨z, hz, hd, fun q hq => ?_⟩
  have lt : (R.ofN X).payoff [(2*x, p)] x q ≤ (R.ofN X).payoff [(2*x, p)] x z := by
    refine le_trans ?_ ht.le
    rw [ArithModel.tiltSup_eq]
    exact le_iSup_of_le ⟨q, hq⟩ le_rfl
  rw [Bundle.payoff_penalty, Bundle.payoff_penalty] at lt
  have hl := add_le_add_left lt (-(↑((x : ℝ) * rk p) : EReal))
  rw [add_assoc, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
    mul_sub, mul_sub, sub_add_eq_add_sub, add_neg_cancel, sub_add_eq_add_sub,
    add_neg_cancel, zero_sub, zero_sub, EReal.coe_neg, EReal.coe_neg] at hl
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hl

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
