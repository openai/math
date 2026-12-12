module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaAlgorithmDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PFCode
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-!
# Relation algorithm including geometric inputs

Extra corroboration for P1 §A. The "joint" result combines
many formats at once, including Gamma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec.GeoRelations

open MumfordTate KZ Deep

/-- Entry of comparison or its inverse. -/
structure Entry extends Framed where
  inverse : Bool
  row : i
  col : i

def Entry.value (x : Entry) : ℂ :=
  (if x.inverse then x.sys.P⁻¹ else x.sys.P).val x.row x.col

def Entry.input (x : Entry) : Format :=
  x.toFramed.input comparisonPP ∧ₙ
  .bool x.inverse ∧ₙ x.i.label.index x.row ∧ₙ x.i.label.index x.col

/-- Specify by a power of π and a KZ period presentation of the multiple.
For entries of inverse comparison at Cell leaves, give directly
(with exponent 0). -/
def Entry.localized (x : Entry) : Format :=
  provide fun n : ℕ => provide fun p =>
    require
      (Relations.period p = some ((Real.pi : ℂ) ^ n * x.value) ∧
        (x.inverse = true → x.expr.tag ≤ 1 → n = 0))
      (.nat n ∧ₙ .standard p)

abbrev Plain := ComplexCode ⊕ Relations.PFCode ⊕ Gamma.Input

def plain : Plain → Option ℂ
  | .inl z => some (decodeComplex z)
  | .inr (.inl z) => Relations.decodePF z
  | .inr (.inr z) => Gamma.decode z

abbrev Atom := Plain ⊕ Entry

set_option synthInstance.maxSize 1000

def input : Atom → Format
  | .inl z => .nat 0 ∧ₙ .standard z
  | .inr x => .nat 1 ∧ₙ x.input

def value : Atom → Option ℂ
  | .inl z => plain z
  | .inr x => some x.value

structure Question where
  base : Relations.BaseCode
  tuple : List Atom
  requests : List Relations.Expr

def Question.input (q : Question) : Format :=
  .standard q.base ∧ₙ .list GeoRelations.input q.tuple ∧ₙ .standard q.requests

def Question.answer (q : Question) : Format :=
  provide fun out : Option Relations.Answer =>
    require
      (match (q.tuple.mapM value).bind fun x => q.requests.mapM (Relations.eval x) with
      | none => out = none
      | some y => ∃ a, out = some a ∧ Relations.Correct (Relations.base q.base) y a)
      (.standard out)

structure Result : Prop where
  convert : Algorithm Entry.input Entry.localized
  joint : Algorithm Question.input Question.answer

end OAI.NumberTheory.Transcendence.Effective.Codec.GeoRelations
