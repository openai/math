module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PFCode
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffDefs

/-!
# Encoding and decoding periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Set Filter Topology

open KZ KZ.Relations

set_option synthInstance.maxSize 500 in
class KZCodec : Prop where
  readPeriod : Can (INPUT p, FIND y : Option periodRing, y.map Subtype.val = period p)
  writePeriod : Can (INPUT z : periodRing, FIND p, period p = some z)
  readPF : Can (INPUT p, FIND y : Option periodField, y.map Subtype.val = decodePF p)
  writePF : Can (INPUT z : periodField, FIND p, decodePF p = some z)

end OAI.NumberTheory.Transcendence.Effective
