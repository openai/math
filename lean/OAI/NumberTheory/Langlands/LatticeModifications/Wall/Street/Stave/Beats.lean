module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Etch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave

/-!
# Columns for width quotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

namespace Stave
variable (s : Stave P a A) (b : a.Block) (i : b.val.Edge)

def beat :=
  s.leaf b i.castSucc * (s.x.input (b.val.edge i) b.val.factor).val

lemma map_beat (f : A →+* B) : f.mapMatrix (s.beat b i) = (s.map f).beat b i := by
  rw [beat,map_mul,map_leaf]
  rfl

lemma leaf_succ :
    s.leaf b i.succ = s.leaf b i.castSucc * b.val.arrow 0 s.x.input i := by
  rw [leaf,pre_succ,leaf,mul_assoc]

variable (he : (P.word.get (b.val.edge i)).factor = b.val.factor)
include he

lemma etch_fwd (hf : b.val.forward = true) :
    Etch ((P.word.get (b.val.edge i)).High b.val.factor) (s.beat b i)
      (chorus (s.leaf b i.castSucc)) (chorus (s.leaf b i.succ)) where
  sound := chorus_mul_unit ..
  mute := by
    rw [beat, mul_assoc, leaf_succ, arrow]
    simp only [hf, ↓reduceIte, Step.cut, Polygon.step, he]
    rfl

lemma etch_rev (hf : b.val.forward = false) :
    Etch (fun j => ¬(P.word.get (b.val.edge i)).High b.val.factor j) (s.leaf b i.castSucc)
      (chorus (s.leaf b i.castSucc)) (chorus (s.leaf b i.succ)) where
  sound := rfl
  mute := by
    rw [leaf_succ, arrow]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Step.cut, Polygon.step, Step.rev_factor, he]
    rw [← mul_assoc, chorus_mul_unit]
    simp [Step.shrink, Step.high_rev, damper]

omit he
lemma etch_aux (j : P.Aux) :
    Etch ((P.step (.inr j)).High ()) (s.x.before (.inr j) ()).val ⊤ (chorus (s.tail j)) where
  sound := chorus_unit _
  mute := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave
