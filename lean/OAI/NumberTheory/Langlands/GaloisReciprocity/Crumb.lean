module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp.Coach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CrossAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Static crumbs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} [R.NeutralTensor] {S : Static} (b : MountOp S R) {i j : Alphabet}

theorem coach_emb {U V : WireSys R.N} (e : U.Emb V) (p : Port i j) (x) :
    e (b.coach U p x) = b.coach V p (e x) := by
  obtain ⟨k,g,rfl⟩ := p.exists_gate
  simp only [coach_trans, coach_gate, coach_left, e.app_map, e.app_cyl]

theorem coach_wires (p : Port i j) (x) :
    b.coach R.wires p x = b.r.pass p x := by
  have L (k : Alphabet) :
      b.coach R.wires (.left i k) x = b.r.pass (.left i k) x := by
    rw [coach_left,Arith.wires_cyl,Regs.pass_left,Sb.tensor_top]
    rfl
  obtain ⟨k,g,rfl⟩ := p.exists_gate
  rw [coach_trans,L,Regs.pass_trans,coach_gate,Regs.pass_gate]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.MountOp

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] (T : Tower B) [House T]
  {S : Static} (b : MountOp S B.R) {i j : Alphabet}

def crumb (d : S.Cut i) : (duo T).pred (b.spark i) :=
  T.enter false (b.trait d)

theorem mass_spark (i : Alphabet) :
    (duo T).mass (b.spark i) = 1 := by
  rw [duo,Tower.ProductLaws.mass]
  exact b.r.rank_tile i

def stub (hb : b.Valid) (d : S.Cut i) : T.unary.pred (b.spark i) :=
  ⟨b.trait d,T.mem_of_clear (hp := hb.clear d)⟩

variable {b} (hb : b.Valid)
include hb

theorem crumb_eq (d : S.Cut i) (x : Bool) :
    crumb T b d = T.axis x (stub T b hb d) := by
  have k : (B.R.ofN (b.spark i)).Clear (b.trait d) := hb.clear d
  rw [crumb,T.enter_clear k false x, T.enter_of_mem x (T.mem_of_clear k)]
  rfl

theorem crumb_const (d : S.Cut i) (x : Bool) :
    (T.const x).mem (crumb T b d) := by
  rw [crumb_eq T hb d (!x)]
  exact T.axis_const (by cases x <;> decide) _

theorem crumb_push (p : Port i j) (d : S.Cut i) :
    crumb T b (S.push p d) = b.coach (duo T) p (crumb T b d) := by
  rw [crumb_eq T hb _ false, crumb_eq T hb _ false, ← b.coach_emb]
  apply congrArg
  refine T.D.sub.incl.injective ?_
  rw [b.coach_emb, b.coach_wires]
  exact hb.push p d

theorem rk_crumb (d : S.Cut i) : rk (crumb T b d) = 1 - rk d := by
  rw [crumb_eq T hb _ false,(T.axis false).rk_app]
  exact hb.rk_trait d

theorem crumb_sup (d e : S.Cut i) :
    crumb T b (d ⊔ e) = crumb T b d ⊓ crumb T b e := by
  simp only [fun d : S.Cut i => crumb_eq T hb d false, ← (T.axis false).app_inf]
  apply congrArg
  apply T.D.sub.incl.injective
  exact hb.sup d e

theorem crumb_inf (d e : S.Cut i) :
    crumb T b (d ⊓ e) = crumb T b d ⊔ crumb T b e := by
  simp only [fun d : S.Cut i => crumb_eq T hb d false, ← (T.axis false).app_sup]
  apply congrArg
  apply T.D.sub.incl.injective
  exact hb.inf d e

theorem crumb_top : crumb T b (⊤ : S.Cut i) = ⊥ := by
  rw [crumb_eq T hb _ false, ← (T.axis false).app_bot]
  apply congrArg
  apply T.D.sub.incl.injective
  exact hb.top

theorem crumb_bot : crumb T b (⊥ : S.Cut i) = ⊤ := by
  rw [crumb_eq T hb _ false, ← (T.axis false).app_top]
  apply congrArg
  apply T.D.sub.incl.injective
  exact hb.bot

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
