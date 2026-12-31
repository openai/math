module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.PerfectMask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessAdd

/-!
# Twins for diagonal losses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] {e : T.Active x} {r : T.Active y} (m : Move T x y)
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Unit] [e.Valid] [r.Valid] [LookAPI] [ActiveTapeAPI]
    (d : e.Diagonal) [d.Good] {c : r.Diagonal} [c.Good] (hc : c.Hinged (m.shift x))

include hc

theorem twin_loss (X : B.R.N) (p : Pattern T x) (hp : p ≤ 0) :
    Twin A e r m ((e.F.bundle X).dark (witnessLine d p))
      ((r.F.bundle X).dark (witnessLine c (m.pat p))) := by
  let f := Function.extend m.diag (fun i => (p.loss i).right (m.shift i.1)) 0
  have g : (m.pat p).loss = fun j => hinge (m.shift x) (f j) := by
    ext j a
    rw [hinge_apply,Pattern.loss_apply]
    unfold f
    by_cases h : j ∈ Set.range m.diag
    · obtain ⟨i,rfl⟩ := h
      rw [m.pat_diag,m.diag.injective.extend_apply,Profile.right_apply,Pattern.loss_apply,
        mul_max_of_nonneg _ _ (scale_pos _).le,mul_zero,mul_neg]
      rfl
    · rw [m.pat_off _ h,Function.extend_apply' _ _ _ h]
      simp
  rw [witnessLine_nonpos d hp, witnessLine_nonpos c ((m.pat_mono hp).trans_eq m.pat_zero),g]
  intro w hw
  have h := perfect_mask A d.hinged_one hw p.loss X
  simp only [hinge_one] at h
  refine ⟨_, h, ?_⟩
  rw [m.emb.app_cyl, m.emb_mask A hw.le (g := f)
      (m.diag.injective.extend_apply _ _) (fun _ hj => Function.extend_apply' _ _ _ hj)]
  exact perfect_mask A hc hw f X
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
