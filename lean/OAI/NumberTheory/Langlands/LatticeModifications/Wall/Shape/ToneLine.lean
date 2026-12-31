module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tone
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane

/-!
# Character and line interpretation of tone

At `hi = true`, `toneLine` is definitionally `high.line`; at `hi = false`
likewise `low.line`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG CategoryTheory

variable {R : Roster} (S : Shape R)
  (i : R.I) (j : (S.profile i).Panel)
  (e : (S.profile i).Factors j) (hi : Bool)

private def pickTone : (S.gd 1).Char :=
  if hi then (S.pane i j e).high.det else (S.pane i j e).low.det

private lemma fn_pickTone {A} (u : (S.gd 1).arr A) :
    (pickTone S i j e hi).fn u = S.tone i j e hi u.actor := by
  cases hi <;> rfl

def toneChar : (S.gd 1).Char where
  fn u := S.tone i j e hi u.actor
  map f u := S.map_tone i j e hi u.actor f
  unit u := by simpa only [fn_pickTone] using (pickTone S i j e hi).unit u
  comp u v h := by simpa only [fn_pickTone] using (pickTone S i j e hi).comp u v h

lemma toneChar_fn {A} (u : (S.gd 1).arr A) :
    (S.toneChar i j e hi).fn u = S.tone i j e hi u.actor := rfl

@[instance_reducible] def toneLine : ELine (S.gd 1) := (S.toneChar i j e hi).line

lemma toneLine_true : S.toneLine i j e true = (S.pane i j e).high.line := rfl
lemma toneLine_false : S.toneLine i j e false = (S.pane i j e).low.line := rfl

lemma panelLine_eq_toneLine : S.panelLine ⟨i,j⟩ =
    S.toneLine i j (((S.profile i).step j).factor) true := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
