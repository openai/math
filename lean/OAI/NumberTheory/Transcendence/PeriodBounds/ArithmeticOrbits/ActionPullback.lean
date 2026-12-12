module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FiberRepresentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags

/-!
# Pullback of arithmetic action

API for §§6–7. Following ArithmeticSystem/Tether.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open MarkedSystems Matrix

variable {H Z : Hall} {I : Type} [DecidableEq I] [Fintype I]

variable (f : Pass Z H)

/-- Marked pass on anchor loops, based by the pass's lift. -/
def pullAnchor : Z.Anchor →* H.Anchor :=
  MonoidHom.mk' (fun p => H.moor (f.lift Z.zero) (f.lift Z.zero) (f.sendLift _ _ p)) (by
    intro p q
    dsimp only [Pass.sendLift]
    rw [Site.FPath.mul_def, f.send_trans _ (f.loc_lift Z.zero).symm, H.moor_trans])

lemma continuous_pullAnchor : Continuous (pullAnchor f) :=
  (H.moor_continuous _ _).comp (f.continuous_send _ _)

private lemma slipSend (x y : Z.Mark) (p : Z.Route (Z.loc x) (Z.loc y)) :
    (f.sendLift Z.zero x (Z.rope x)).trans (f.sendLift _ _ p) =
      (f.sendLift _ _ (Z.moor x y p)).trans (f.sendLift Z.zero y (Z.rope y)) := by
  unfold Pass.sendLift
  rw [← f.send_trans, ← f.send_trans, Z.rope_moor]

private lemma rope_trivial (x : Z.Mark) :
    H.moor _ _ (f.sendLift Z.zero x (Z.rope x)) = 1 := by
  rw [Hall.rope, f.sendLift_sail, H.moor_sail]

lemma pullAnchor_moor (x y : Z.Mark) (p : Z.Route (Z.loc x) (Z.loc y)) :
    pullAnchor f (Z.moor x y p) = H.moor (f.lift x) (f.lift y) (f.sendLift _ _ p) := by
  have e := congrArg (H.moor (f.lift Z.zero) (f.lift y)) (slipSend f x y p)
  rw [H.moor_trans _ (f.lift x), H.moor_trans _ (f.lift Z.zero), rope_trivial,
    rope_trivial, one_mul, mul_one] at e
  exact e.symm

variable (ρ : H.Anchor →* GL I ℤ_[2])

def pullbackRepHom := ρ.comp (pullAnchor f)

lemma action_pullbackRep (c : Continuous ρ) : Action (pullbackRep ρ f) :=
  ⟨pullbackRepHom f ρ, rfl, c.comp (continuous_pullAnchor f)⟩

def reachHom : Z.Anchor →* GL I ℚ_[2] :=
  (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])).comp (pullbackRepHom f ρ)

lemma arithmetic_eq : arithmetic ρ f = (reachHom f ρ).range :=
  Subgroup.closure_eq (reachHom f ρ).range

lemma mem_arithmetic {g : GL I ℚ_[2]} :
    g ∈ arithmetic ρ f ↔ ∃ p, reach ρ f p = g := by
  rw [arithmetic_eq]; rfl

lemma reach_mem (p : Z.Anchor) : reach ρ f p ∈ arithmetic ρ f :=
  (mem_arithmetic _ _).mpr ⟨_,rfl⟩

lemma integral_arithmetic : Integral (arithmetic ρ f) := by
  intro g hg
  obtain ⟨p,rfl⟩ := (mem_arithmetic _ _).mp hg
  intro i j
  exact ((pullbackRep ρ f p).val i j).property

variable {X : ArithmeticSystem 2 H I}

lemma reach_onAnchorZ (h : X.Integral) (p : Z.Anchor) :
    reach h.onAnchorZ f p = (X.pull f).onAnchor p := by
  rw [reach, pullbackRep, h.up_onAnchorZ, X.onAnchor_moor]
  rfl

lemma arithmetic_onAnchorZ (h : X.Integral) :
    arithmetic h.onAnchorZ f = Gamma X f := by
  have e : reachHom f h.onAnchorZ = (X.pull f).onAnchor :=
    MonoidHom.ext (reach_onAnchorZ f h)
  rw [arithmetic_eq, e, Gamma]

lemma Gamma_id (X : ArithmeticSystem 2 H I) :
    Gamma X (Pass.id H) = X.onAnchor.range := by
  rw [Gamma, ArithmeticSystem.pull_id]

lemma integral_Gamma (h : X.Integral) : Integral (Gamma X f) := by
  rw [← arithmetic_onAnchorZ f h]
  exact integral_arithmetic _ _

lemma pullAnchor_id (p : H.Anchor) : pullAnchor (Pass.id H) p = p :=
  (congrArg (H.moor H.zero H.zero) (Pass.id_sendLift _ _ _)).trans (H.moor_anchor p)

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
