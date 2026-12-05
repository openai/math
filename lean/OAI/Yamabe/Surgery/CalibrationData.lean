module

public import OAI.Yamabe.Surgery.CoframeWedge

/-!
A signed calibration records the metric, weight, signed area and phase orbit of the canonical form
with its weighted torsion. Passing to a calibration class forgets the choice of sign.
-/

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Surgery
open Manifolds

/-- A pointwise recipe, including sign. -/
@[ext] structure SignedCalibration (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  metric : Gram E
  weight : ℝ
  logDerivative : Alternating E ℝ 1
  area : Alternating E ℝ 2
  phaseClass : Set (Alternating E ℂ 2 × Alternating E ℂ 3)
  deriving Inhabited

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bound on evaluations on unit-ball vectors. -/
def UnitBallBound {n : ℕ} (g : Gram E) (c : ℝ) (a : Alternating E F n) : Prop :=
  ∀ v : Fin n → E, (∀ i, g (v i) (v i) ≤ 1) → ‖a v‖ ≤ c

namespace SignedCalibration

def ofFrame (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3) :
    SignedCalibration E :=
  ⟨complexGram e + complexGram f, q, l, complexArea e + complexArea f, phaseOrbit (e ⋏ᵢ f) n⟩

def Representable (w : SignedCalibration E) : Prop := ∃ e f q l n, w = ofFrame e f q l n

def pull (L : E →L[ℝ] F) (w : SignedCalibration F) : SignedCalibration E :=
  ⟨w.metric.pull L, w.weight, w.logDerivative.pull L, w.area.pull L,
    (fun p => (Alternating.pull L p.1, Alternating.pull L p.2)) '' w.phaseClass⟩

def flip (w : SignedCalibration E) : SignedCalibration E :=
  ⟨w.metric, w.weight, w.logDerivative, -w.area,
    (fun p => (conjPart p.1, conjPart p.2)) '' w.phaseClass⟩

/-- Flip iff s is negative. -/
def signed (s : ℤ) (w : SignedCalibration E) : SignedCalibration E :=
  if 0 ≤ s then w else w.flip

def volume (w : SignedCalibration E) : Alternating E ℝ 4 := (1/2 : ℝ) • (w.area ⋏ᵣ w.area)

lemma pull_flip (L : E →L[ℝ] F) (w : SignedCalibration F) :
    pull L w.flip = (pull L w).flip := by
  refine SignedCalibration.ext rfl rfl rfl ?_ ?_
  · rfl
  · simp only [pull, flip, Set.image_image]
    rfl

end SignedCalibration

/-- Unsigned, the quotient forgetting the flip. -/
def CalibrationClass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Quot (fun u v : SignedCalibration E => u.flip = v)

def SignedCalibration.forgetSign (w : SignedCalibration E) : CalibrationClass E := Quot.mk _ w

@[simp] lemma SignedCalibration.forgetSign_flip (w : SignedCalibration E) : w.flip.forgetSign = w.forgetSign := by
  symm; exact Quot.sound rfl

namespace CalibrationClass

instance : Inhabited (CalibrationClass E) := ⟨(default : SignedCalibration E).forgetSign⟩

@[elab_as_elim] theorem inductionOn {motive : CalibrationClass E → Prop} (w : CalibrationClass E)
    (bolt : ∀ u : SignedCalibration E, motive u.forgetSign) : motive w :=
  Quot.inductionOn w bolt

def lift {α : Sort*} (f : SignedCalibration E → α) (hf : ∀ w, f w.flip = f w) :
    CalibrationClass E → α :=
  Quot.lift f (by rintro a b (h : a.flip = b); exact h ▸ (hf a).symm)

def metric : CalibrationClass E → Gram E := lift SignedCalibration.metric (fun _ => rfl)

def weight : CalibrationClass E → ℝ := lift SignedCalibration.weight (fun _ => rfl)

def logDerivative : CalibrationClass E → Alternating E ℝ 1 :=
    lift SignedCalibration.logDerivative (fun _ => rfl)

def axis : CalibrationClass E → Set (Alternating E ℝ 2) :=
  lift (fun w => {w.area, -w.area}) fun w => by
    change {-w.area, - -w.area} = _
    rw [neg_neg, Set.pair_comm]

def volume (w : CalibrationClass E) : Alternating E ℝ 4 := SignedCalibration.volume (Quot.out w)

def pull (L : E →L[ℝ] F) : CalibrationClass F → CalibrationClass E :=
  lift (fun w => (SignedCalibration.pull L w).forgetSign) (by simp [SignedCalibration.pull_flip])

def Representable (w : CalibrationClass E) : Prop :=
    ∃ u : SignedCalibration E, u.Representable ∧ w = u.forgetSign

end CalibrationClass
end Yamabe.Surgery

end

end OAI
