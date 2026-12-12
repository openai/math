module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RecoveryEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PackedSeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExperimentVertices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ModeLayout

/- First half extracted to SparkLamp for torch provenance. -/

/-! From the expense of the recovery experiment to slot-guarantees. -/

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

local notation "layout" =>
  ArithmeticLayout.partition (duetRack (I (Prod.fst z)) (Bin.r (Plan.bin p z)))

variable (flagTemplateLaws : FlagTests.FlagTemplateLaws F.C)
include flagTemplateLaws

variable {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
include hu hv

variable [∀ X, WSpace (Dome F.C S X)]

lemma plays_torch (h : r.Hot)
    (J : ℝ) (x : A (p.M I z)) (t : unitInterval) :
    (p.torch I z t u v).Plays r g J x (fun c =>
      fee F c.n (r.modeSafe c.n) layout u v (c.act (thaw G J x)).val (g c.n z) t) := by
  refine ⟨_, h.promises.prod (r.season.plays_act (thaw G J x))
    (h.plays_dress (p.wick I z u v)), fun c => ?_⟩
  erw [serve, r.torch I p g z c.n flagTemplateLaws hu hv t, AuxiliaryCompletion.put_run, CoreState.val_run,
    CoreState.val_pack, h.dress_val, r.wick I p z c.n hu hv,
    ← (r.K c.n).serve_pack (p.inputsOf I) z, dist_run, dist_comm]
  exact le_rfl

omit hu hv in
theorem lit (h : r.Hot) {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (t : unitInterval) (song : BlockStates I R A) :
    Basket.Lit I T J p t r g song fun i c =>
      fee F c.n (r.modeSafe c.n) (duetRack (I i.1) (p.bin i).r).partition J (J+T)
        (c.act (thaw G J (p.light I i song))).val (g c.n i) t :=
  fun i => r.plays_torch I p g i flagTemplateLaws hJ (add_nonneg hJ hT) h J _ t

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders
