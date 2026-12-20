module

public import OAI.NumberTheory.ShaFiniteness.Tape.Theory
public import OAI.NumberTheory.ShaFiniteness.FS.Spec

/-!
# SpecRank action on tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} {S : Square D} (t : Tape S) [t.Register]

lemma specRank : SpecRank D.n t.act where
  add := t.act_add
  mul := t.act_mul
  one := t.act_one
  range hr hp := by
    rw [t.len_act_range hr hp, show t.Reg.vol = 1 from t.total_cut, one_mul]

lemma specAction : SpecAction D.n t.act := t.specRank.1

end OAI.NumberTheory.ShaFiniteness.Tape
