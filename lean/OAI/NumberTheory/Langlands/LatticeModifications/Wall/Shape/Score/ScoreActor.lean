module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
public import OAI.NumberTheory.Langlands.TeichmullerDigits

/-!
# Rational actor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R}
  {A : Type} [CommRing A] [ZeroCast A R.p]
  {B : Type} [CommRing B] [ZeroCast B R.p]

abbrev Transfer (x y : S.Score A) (a : S.Changes (WittVector R.p A)) : Prop :=
  Shape.Transfer x y a

variable {x y : S.Score A} {a b : S.Changes (WittVector R.p A)}

lemma Transfer.map (h : x.Transfer y a) (f : A →+* B) :
    (x.map f).Transfer (y.map f) (Changes.map (WittVector.map f) a) :=
  Shape.Transfer.map h (fun _ => Tags.rationalHom _ _ _ f) (fun _ => rfl)

variable [PerfectRing A R.p]

lemma exists_transfer (h : x.strings = y.strings) : ∃ a, x.Transfer y a :=
  Shape.Transfer.of_string Laurent.of_injective (fun i => congrFun h i)

lemma Transfer.unique (h : x.Transfer y a) (k : x.Transfer y b) : a = b :=
  Shape.Transfer.unique Laurent.of_injective h k

lemma map_injective [PerfectRing B R.p] {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (map (S := S) f) := by
  have hl : Function.Injective (Laurent.map (p := R.p) f) := by
    intro _ _ h; exact Laurent.ext_digit fun i => hf (by rw [← Laurent.digit_map, ← Laurent.digit_map,h])
  have hw : Function.Injective (WittVector.map (p := R.p) f) := by
    intro _ _ h; exact Laurent.of_injective (hl (by rw [Laurent.map_of,Laurent.map_of,h]))
  intro x y h
  apply ext
  · funext i
    exact Profile.VertexData.ext
      (fun j => Gauge.map_injective hw (congrArg (fun s => (s i).data.before j) h))
      (Gauge.map_injective hw (congrArg (fun s => (s i).data.last) h))
  · funext i
    exact Gauge.map_injective hl (congrArg (fun s => (s i).close) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
