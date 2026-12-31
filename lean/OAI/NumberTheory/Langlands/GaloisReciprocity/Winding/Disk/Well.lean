module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Ink
public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.LMSProduct

/-!
# Inks from joint Jensen inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine ArithmeticIntersections

variable [LMS.RevalueAPI.{0}]

variable {p : Nat.Primes} {B : Base} {e : (B.prime p).Eval} {A : Row B.R.B}

/-- Study on the line. -/
structure Course (S : Study (Ground p)) : Prop where
  domain : S.Domain Set.univ
  coord : S.RegOn Set.univ id

abbrev RowInk (e : (B.prime p).Eval) (A : Row B.R.B) :=
  Ink p (Weight A.dimPos (e.system A))

structure Drip (S : Study (Ground p)) (m : Marking B) (I : RowInk e A) : Prop
    extends InkOK I where
  shift_input {U f h} : IsOpen U → f ∈ m p e S U A → HarmOn U h →
    I U (fun z => ⟨BT.shift (f z) (h z)⟩)
  tooth {U f} (q : e.system A) : IsOpen U → f ∈ m p e S U A →
    (∃ μ, ∀ z, pt z ∈ U → displacement q (f z) = μ) →
      ∀ h : ℝ, I U (fun z => ⟨q ⊓ BT.shift (f z) h⟩)

def Wet (m : Marking B) (I : RowInk e A) : Prop :=
  ∃ S, Course S ∧ Drip S m I

variable {m m' : Marking B} {I : RowInk e A}

lemma Wet.ok (h : Wet m I) : InkOK I :=
  h.choose_spec.2.toInkOK

lemma Wet.mono (h : Wet m I) (h' : m' ≤ m) : Wet m' I := by
  obtain ⟨S,hS,h⟩ := h
  exact ⟨S,hS,{
    toInkOK := h.toInkOK
    shift_input hU hf := h.shift_input hU (h' _ _ _ _ _ hf)
    tooth q hU hf := h.tooth q hU (h' _ _ _ _ _ hf)
  }⟩

class WellAPI : Prop where
  partner [LMS.RevalueAPI.{0}] {p : Nat.Primes} {B : Base} {m : Marking B} :
    m.JointAt p → ∀ (e : (B.prime p).Eval) A D,
      ∃ I J, Partner (e.system.product A D) I J ∧ Wet m I ∧ Wet m J

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
