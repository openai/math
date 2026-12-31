module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Roll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Placed
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire

/-!
# Echoes are placements
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X : L.Spool}

open Wires

variable [SecondCountableTopology T.K] [L.CoreScores] [L.Running]
variable {w : B.pool.Word}

lemma exists_echo (h : X.tag = w.baseObj) :
    ∃ e, X.Placed e ∧ ∀ x, e x = echo X h x := by
  have get {Z : L.wires.C} (h : Z = w.baseObj) :
      ∃ e : L.wires.End Z →ₐ[B.k] B.model.R, L.frame.Lands e ∧
        ∀ x, e x = B.put w (h ▸ KEnd.hom x) := by
    subst Z
    let f := L.frame_good.toSound.place w
    exact ⟨f,Frame.Lands.of_word (F:=L.frame) (f:=f) w (fun _ => rfl), fun _ => rfl⟩
  obtain ⟨e,he,j⟩ := get h
  refine ⟨e.comp X.sendEnd, ⟨e,he,rfl⟩, fun x => ?_⟩
  rw [AlgHom.comp_apply, j, X.hom_sendEnd]
  rfl

def echoMap (h : X.tag = w.baseObj) : X.End →ₐ[B.k] B.model.R :=
  (exists_echo h).choose

lemma echo_placed (h : X.tag = w.baseObj) : X.Placed (echoMap h) :=
  (exists_echo h).choose_spec.1

lemma echoMap_eq (h : X.tag = w.baseObj) (x) : echoMap h x = echo X h x :=
  (exists_echo h).choose_spec.2 _

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
