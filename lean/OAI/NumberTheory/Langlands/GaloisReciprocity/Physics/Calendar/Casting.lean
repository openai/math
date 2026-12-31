module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.PivotTag

/-!
# Casting scripts

Two sources of patterns: canonical marker offsets and raw rows. Sensor
readings themselves are scripts up to singleton-stack identification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)

variable {ι n κ : Type} [Fintype n] [Fintype κ]

def recipe (R : c.Keys κ) (m : n → c.Mark κ) : c.patterns n :=
  fun a ↦
  { low := fun y j ↦ c.mic R (m j) a y
    high := fun x ↦ ∑ j, c.amp R (m j) a (x j) }

def explicitPat (r : n → c.Row) : c.patterns n :=
  fun a ↦
  { low := fun y j ↦ r j a ⬝ᵥ y
    high := fun x ↦ ∑ j, x j • r j a }

section
variable [Fact c.Valid] [Thermal]

theorem recipe_voices (R : c.Keys κ) (b : Ori) (m : n → c.Mark κ) :
    c.Voices R b (c.recipe R m) m := by
  cases b with
  | low => exact fun y ↦ funext fun j ↦ c.val_mic R (m j) y
  | high =>
    intro x
    funext i
    rw [payload_apply, Finset.sum_apply]
    simp only [recipe, Finset.sum_apply]
    rw [c.val_sum (fun j a t ↦ c.amp R (m j) a (x a t j) i)]
    exact Finset.sum_congr rfl fun j _ ↦ c.val_amp R (m j) (fun a t ↦ x a t j) i


def Utters (R : c.Keys κ) (b : Ori) (r : c.Row) (m : c.Mark κ) : Prop :=
  match b with
  | .low => c.listen R m = c.solo r
  | .high => c.speak R m = c.choir r

theorem explicit_voices {R : c.Keys κ} {b : Ori} {r : n → c.Row} {m : n → c.Mark κ}
    (h : ∀ j, c.Utters R b (r j) (m j)) :
    c.Voices R b (c.explicitPat r) m := by
  cases b with
  | low =>
    intro y
    funext j
    rw [show c.listen R (m j) = _ from h j]
    exact c.val_solo _ _
  | high =>
    intro x
    funext i
    rw [payload_apply, Finset.sum_apply]
    simp only [explicitPat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [c.val_sum (fun j a t ↦ x a t j * r j a i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show c.speak R (m j) = _ from h j]
    convert c.val_choir (r j) (fun a t ↦ x a t j) i using 2
    exact funext fun _ ↦ funext fun _ ↦ mul_comm _ _
    rfl

end

variable [Fintype ι]

def enact (r : n → c.Row) (e : n ↪ ι) (g : c.Peek ι) : c.Script ι n where
  slot := e
  pat := c.explicitPat r
  peek := g

theorem score_enact (b : Ori) (r : n → c.Row) (e : n ↪ ι)
    (g : c.Peek ι) (a : c.Pane) :
    (c.enact r e g).score b a =
      (c.d a.1).S.run (plug _ (g a).symm.port)
        ((c.d a.1).sheet b (fun j ↦ r j a) e) := by
  rw [Script.score, ← Climate.tag_trans, Instrument.sheet, stack, ← Climate.tag_trans,
    ← Climate.tag_trans]
  have port_eq : ((c.explicitPat r a).port b) =
      stackPort (.refl _) b (fun j ↦ r j a) := by cases b <;> rfl
  dsimp only [Script.main, Pattern.main, Script.turn, enact, jack]
  have h := stackPort_trans (.refl _) (fun j ↦ r j a) (c.d a.1).p b
  rw [Port.refl_trans] at h
  rw [port_eq, h]
  rfl

variable [DecidableEq ι]

def sensorSlot (w : Sensor ι) : Fin 1 ↪ ι := ⟨fun _ ↦ w.slot, fun _ _ _ ↦ Subsingleton.elim ..⟩

def sensorPeek (w : Sensor ι) : c.Peek ι :=
  match w.frame with
  | none => fun _ ↦ .refl _
  | some F => c.peekFrame fun _ ↦ F

def sensorScript (r : c.Row) (w : Sensor ι) : c.Script ι (Fin 1) :=
  c.enact (fun _ ↦ r) (sensorSlot w) (c.sensorPeek w)

theorem score_sensor (b : Ori) (r : c.Row) (w : Sensor ι) (a : c.Pane) [Nontrivial (c.W a)]
    (h : (c.d a.1).C.Valid) :
    (c.sensorScript r w).score b a = (c.d a.1).read b (r a) w := by
  rw [sensorScript, score_enact, Instrument.sheet, Instrument.read,
    ← h.pivot_singleton _ _ _ 0, ← Rack.run_trans, ← Rack.run_trans]
  have e :
      ((wireCoord (c.W a) (0 : Fin 1)).trans (bank (c.W a) (sensorSlot w))).trans
        (c.sensorPeek w a).symm.port = (c.d a.1).eye w := by
    rw [bank, ← Port.trans_assoc, wireCoord, wireSelect, Port.coord_select_const,
      Instrument.eye, sensorPeek]
    cases w.frame <;> rfl
  rw [← e]
  rfl

omit [DecidableEq ι] in
def constant : Vec ι →ₗ[ℂ] c.StemVec ι where
  toFun v i := algebraMap ℂ c.J (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] in
@[simp] theorem coast_constant (v : Vec ι) : coast (c.constant v) = v := rfl

variable [Fact c.Valid] [Thermal]

theorem means_sensor {R : c.Keys κ} {b : Ori} {r : c.Row} {m : c.Mark κ}
    (h : c.Utters R b r m) (w : Sensor ι) :
    (c.sensorScript r w).Means R b (fun _ ↦ (m, c.constant (w.vec b))) := by
  let F := w.frame.getD 1
  have hp : c.Sees (c.sensorPeek w) (launch c.all F) := by
    unfold sensorPeek F
    cases w.frame
    · rw [Option.getD_none, map_one]; exact c.sees_id
    · exact c.sees_cast (cast_launch _)
  have vx : w.vec b = ev (sight F b) (axis w.slot) := by
    unfold Sensor.vec F
    cases w.frame <;> cases b <;> simp [sight]
  have e : face (launch c.all F) b = launch c.all (sight F b) := by
    cases b
    · ext i j : 2
      exact star_algebraMap (F.val j i)
    · rfl
  have e' : (fun _ ↦ (m,c.constant (w.vec b))) =
      c.pin b (launch c.all F) (sensorSlot w) (fun _ ↦ m) := by
    funext j
    rw [pin, vx, e]
    congr 1
    funext i
    change algebraMap ℂ c.J (ev (sight F b) (axis w.slot) i) = _
    rw [ofLp_ev, axis]
    simp
    rfl
  rw [e']
  exact (c.sensorScript r w).means_pin b (c.explicit_voices (fun _ ↦ h)) hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
