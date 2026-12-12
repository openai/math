module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.UniformPreparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RecoverySyntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExperimentVertices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ModeLayout

/-! Literal torch evaluation. Factored from DiskSubmean as-is;
credits as Tail. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT TorchScene Seating
open scoped Alphabet

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r : RecoveryOrders G F S)
  {B : Type} [Fintype B] (I : B → Type) [∀ b, Finite (I b)]
  {R : B → ℕ → Type} {N : ℕ} (p : Plan R N)
  (g : r.Acts (p.inputsOf I)) (z : B × Fin N)

abbrev modeSafe (n : ℕ) := (r.mode n).safe F.C.mood

local notation "layout" =>
  ArithmeticLayout.partition (duetRack (I (Prod.fst z)) (Bin.r (Plan.bin p z)))

variable (n : ℕ)

omit [Fintype B] in
lemma wick {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (r.K n).warm F.C (p.wick I z u v) = F.stepRead n layout u v := by
  erw [Plan.wick, beam, ArithmeticPlans.warm_perm, ArithmeticPlans.warm_tensor, ArithmeticPlans.warm_tile,
    ArithmeticPlans.warm_tile, max_eq_left hu, max_eq_left hv]
  rfl

abbrev targetWire := r.table n (p.M I z × p.M I z) .one

abbrev turnGate : screen F n (p.M I z) (r.modeSafe n) ⇝ r.targetWire I p z n :=
  AdmissibleGate.perm ((r.K n).serve (p.inputsOf I) z)

lemma shot {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (r.K n).dine F.C (g n) (SeedTree.shot (P := p.inputsOf I) z (p.wick I z u v)) =
      run (r.turnGate I p z n) (moved F n layout u v (g n z)) := by
  erw [ArithmeticPlans.dine_shot, r.wick I p z n hu hv]
  rfl

variable (flagTemplateLaws : FlagTests.FlagTemplateLaws F.C)
include flagTemplateLaws

lemma wick_mode {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (r.K n).dine F.C (g n) (.known .one (.tensor (.tile (p.M I z) 0) (p.wick I z u v))) =
      run (r.turnGate I p z n) (edge F n _ layout u v) := by
  erw [ArithmeticPlans.dine_known, ArithmeticPlans.warm_tensor, ArithmeticPlans.warm_tile, max_self, mul_zero,
    flagTemplateLaws.ghz_zero, r.wick I p z n hu hv, edge, turnGate,
    (r.K n).serve_pack (p.inputsOf I) z]
  rfl

variable {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
include hu hv

lemma torch (t : unitInterval) :
    (r.K n).dine F.C (g n) (p.torch I z t u v).meal =
      run (r.turnGate I p z n) (recoup F n layout u v (g n z) t) := by
  unfold Plan.torch
  dsimp only
  erw [ArithmeticPlans.dine_blend, r.shot I p g z n hu hv,
    r.wick_mode I p g z n flagTemplateLaws (div_nonneg hu t.2.1) (div_nonneg hv t.2.1),
    recoup, run_chord]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders
