module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffFrontCodec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecWrite

/-!
# Exporting measurement output
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.External

open AlgebraicGeometry CategoryTheory Matrix
open Effective Codec Deep Groups Measurement Cell Trellis
open J.External (procedure)

local notation "cc" => algebraMap ℚ ℂ

variable (pp : PP)

lemma export_primitive [CellAPI] :
    Can (ALL (n : Idx) [ERep n] (X : Sys ⊥ n),
      getE n.label ⟶ₑ Algorithm.primitivePresentation pp X ⟶ₑ (primitive pp X).task) := by
  eff_intro n _ X _ p
  eff_obtain A ι rP e d m r t f he := p
  eff_obtain l := can_make_label ι
  · eff
  eff_obtain k := can_make_label m
  · eff
  simp only [primitive, task_provide, task_require]
  eff_use A.obj
  eff_use inferInstance
  eff_use .of l
  eff_use rP
  eff_use e
  eff_use d
  eff_use .of k
  eff_use r
  eff_use t
  eff_use f
  eff_split
  · eff_apply encode (schemeData A.obj ∧ₑ getE l.n ∧ₑ schemeData (PSpace.rel ι (Sp ℚ)) ∧ₑ
      getE e ∧ₑ getE d ∧ₑ getE k.n ∧ₑ frameData r ∧ₑ getE t ∧ₑ getE f)
    · eff
    · eff
  · exact he

variable [EtaleAnFacts]

lemma export_actual :
    Can (ALL n : EFI, INPUT l : Label n, ALL V : Sys ⊥ n,
      Algorithm.actualFront pp V ⟶ₑ (actual pp l V).task) := by
  eff_intro n l V h
  eff_obtain B F I R hR := h
  eff_obtain f := can_make_label F
  · eff
  eff_obtain i := can_make_label I
  · eff
  simp only [actual, task_provide, task_require]
  eff_use B
  eff_use .of f
  eff_use .of i
  eff_use R
  eff_split
  · eff_apply encode (getE B ∧ₑ getE f.n ∧ₑ getE i.n ∧ₑ getE R.toFront) <;> eff
  · exact hR

variable [GeneratorInput]

lemma export_mixed :
    Can (ALL (n : Idx) [ERep n] (Y : Sys ⊥ n),
      getE n.label ⟶ₑ Algorithm.mixedMeasurement pp Y ⟶ₑ (mixedOutput pp Y).task) := by
  eff_intro n _ Y _ h
  eff_obtain m V q hq := h
  eff_obtain k := can_make_label m
  · eff
  simp only [mixedOutput, task_provide, task_require]
  eff_use .of k
  eff_use V
  eff_use q
  eff_split
  · eff_apply Codec.can_pair
    · eff_apply writer_presentation ⊥ m
      · eff_apply (GeneratorInput.numberField ⊥)
      · eff
      · eff
    eff_apply Codec.can_pair
    · eff_apply export_actual m <;> eff
    eff_apply encode (getE q) <;> eff
  · exact hq

omit [GeneratorInput] [EtaleAnFacts] in
lemma put_table :
    Can (ALL (ι : Type) [ERep ι], INPUT k : Label ι, ALL p : ι → Format,
      (INPUT i, (p i).task) ⟶ₑ (table k p).task) := by
  eff_intro ι _ k p _
  eff_apply encode (INPUT i, (p i).task)
  · eff_apply codec_table
    · eff
    · eff_intro i
      eff_apply codec_intro <;> eff
  · eff

lemma export_pure [CellAPI] :
    Can (ALL (n : Idx) [ERep n] (Y : Sys ⊥ n),
      getE n.label ⟶ₑ Algorithm.pureMeasurement pp Y ⟶ₑ (pureOutput pp Y).task) := by
  eff_intro n _ Y _ h
  eff_obtain l m V q j hq := h
  eff_obtain t := can_make_label l
  · eff
  eff_obtain f := can_choose l (fun i => Label (m i)) (fun _ => getE)
  · eff
  · eff_intro i
    eff_apply can_make_label
    eff
  eff_obtain k := can_make_label (Σ i, (m i).α)
  · eff
  simp only [pureOutput, task_provide, task_require]
  eff_use .of t
  eff_use fun i => .of (f i)
  eff_use k
  eff_use V
  eff_use q
  eff_use j
  eff_split
  · eff_apply Codec.can_pair
    · eff_apply put_table l t
      · eff
      eff_intro i
      eff_apply Codec.can_pair
      · eff_apply writer_presentation ⊥ (m i)
        · eff_apply (GeneratorInput.numberField ⊥)
        · eff
        · eff
      eff_apply Codec.can_pair
      · eff_apply export_primitive <;> eff
      eff_apply put_table (m i) (f i)
      · eff
      eff_intro j
      unfold Label.index
      eff
    eff_apply Codec.can_pair
    · eff_apply export_actual (.of (Σ i, (m i).α)) <;> eff
    eff_apply encode (getE q ∧ₑ getE j) <;> eff
  · exact hq

end OAI.NumberTheory.Transcendence.MumfordTate.M.External
