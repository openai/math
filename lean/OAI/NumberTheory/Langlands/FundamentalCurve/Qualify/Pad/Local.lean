module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.LI.LocalIso
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Expr
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
import OAI.Combinatorics.Langlands.LatExpr.Value
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof

/-!
# Local naturality of expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {P : PrimePlaces R}
variable {A B : R.N} (p : Pad (R.ofN A) (R.ofN B))
variable [GermSpecAPI] (s : Sight P D) (b : ℝ)

theorem local_eval
    (F : s.γ.Cut (R.ofN A) b → s.γ.Cut (R.ofN B) b)
    (scale : ScalesGap p.rank F)
    (mark : ∀ c, F (s.γ.mark (R.ofN A) b c) = s.γ.mark (R.ofN B) b c)
    (bar : ∀ X, F (s.γ.bar (R.ofN A) b X) =
      s.γ.bar (R.ofN B) b (fun n => p.pad (X n)))
    (z : TimeGroup G) (e : Expr D A) :
    F (s.atDepth b z e) = s.atDepth b z (p.expr e) := by
  unfold Sight.atDepth expr
  rw [LatExpr.eval_map]
  refine LatExpr.eval_eq _ scale.sup scale.inf _ (fun x => ?_)
  cases x with
  | fixed X => exact bar (fun _ => X)
  | jet Y h =>
    simp only [leaf, Sight.probe, Probe.window, bar, p.turn_pad h]
  | step g =>
    change F ((Probe.mark _).window _ _) = (Probe.mark _).window _ _
    rw [Probe.window_mark, Probe.window_mark, mark]

theorem eval_exists :
    ∃ F : s.γ.Cut (R.ofN A) b → s.γ.Cut (R.ofN B) b,
      ScalesGap p.rank F ∧
      ∀ z e, F (s.atDepth b z e) = s.atDepth b z (p.expr e) := by
  have r := GermCylinderAPI.cyl_right s.γ p.carrier (R.ofN A)
  have i := LI.cylinder s.γ (p.carrier.tensor (R.ofN A)) (R.ofN B) p.e
  let F := LI.mv s.γ (p.carrier.tensor (R.ofN A)) (R.ofN B) p.e b ∘
    s.γ.right p.carrier (R.ofN A) b
  have sc : ScalesGap p.rank F := by
    constructor
    intro X Y
    simp only [F, Function.comp_apply, i.gap_map, r.gap_map, mul_one]
    rfl
  refine ⟨F, sc, p.local_eval s b F sc
    (fun c => by unfold F; rw [Function.comp_apply, r.map_mark, i.map_mark]) ?_⟩
  intro X
  unfold F; rw [Function.comp_apply, s.good.right_bar, LI.bar _ _ _ _ _ s.good]
  rfl

variable (Z : R.N) (z : TimeGroup G) (e : Expr D A)

theorem eval_left :
    s.γ.right (R.ofN Z) (R.ofN A) b (s.atDepth b z e) =
      s.atDepth b z ((left Z A).expr e) := by
  have r := GermCylinderAPI.cyl_right s.γ (R.ofN Z) (R.ofN A)
  exact local_eval (left Z A) s b _ (r.scales b) (r.map_mark b)
    (fun X => by simp only [s.good.right_bar, left_pad]; rfl) z e

theorem eval_right :
    s.γ.left (R.ofN A) (R.ofN Z) b (s.atDepth b z e) =
      s.atDepth b z ((right A Z).expr e) := by
  have r := GermCylinderAPI.cyl_left s.γ (R.ofN A) (R.ofN Z)
  exact local_eval (right A Z) s b _ (r.scales b) (r.map_mark b)
    (fun X => by simp only [s.good.left_bar, right_pad]; rfl) z e

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem g_expr (f : Profile G) (e d : Expr D A) :
    s.g f (p.expr e) (p.expr d) = s.g f e d * p.rank := by
  unfold Sight.g
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨F,h,eq⟩ := p.eval_exists s (delay f x)
  unfold Sight.gapAt
  rw [← eq, ← eq, h.map_gap]
  ring

theorem d_expr (f : Profile G) (e d : Expr D A) :
    s.d f (p.expr e) (p.expr d) = s.d f e d * p.rank := by
  unfold Sight.d
  rw [g_expr, g_expr, add_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
