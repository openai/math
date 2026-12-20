module

public import OAI.NumberTheory.ShaFiniteness.Tape.Spec
public import OAI.NumberTheory.ShaFiniteness.Direct.Spec

/-!
# Blocks and offsets on tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {S : Square D} (t : Tape S) [t.Register]
  {ι : Type} [Fintype ι] (b : D.S ⟶ᵢ fixed ι)

abbrev blocks := t.specAction.blocks b

lemma blocks_block (i : ι) :
    (t.blocks b).block i = (t.act (Op.block b i)).range := rfl

lemma blocks_mask (s : Set ι) :
    (t.blocks b).mask s = (t.act (Op.blocks b s)).range :=
  t.specAction.blocks_mask ..

lemma blocks_split (U) :
    (t.blocks b).Split U ↔ ∀ i, t.Stable (Op.block b i) U :=
  t.specAction.blocks_split ..

variable [FlagTheory.{1}]

abbrev offset := (t.blocks b).flag

lemma cut_offset (s : ι → ℝ) (r : ℝ) :
    cut (t.offset b s) r = (t.act (Op.blocks b {i | r ≤ s i})).range :=
  t.specAction.cut_blocks_flag ..

end OAI.NumberTheory.ShaFiniteness.Tape
