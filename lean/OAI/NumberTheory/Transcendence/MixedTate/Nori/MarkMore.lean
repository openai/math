module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Mark
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Further facts on markings -/
@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable (S : Scheme.{0}) (ι : Type) [Finite ι]

instance : Etale (markObj S ι).π := by
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  apply mark_source
  intro i
  rw [(markIn S i).over]
  change Etale (𝟙 S)
  infer_instance

instance : LocallyQuasiFinite (markObj S ι).π := by
  let : IsZariskiLocalAtSource (@LocallyQuasiFinite.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
  apply mark_source
  intro i
  rw [(markIn S i).over]
  change LocallyQuasiFinite (𝟙 S)
  infer_instance

variable (k : Type) [Field k]

instance : IsFinite (markObj (Sp k) ι).π :=
  IsFinite.of_locallyQuasiFinite _

instance : IsProjective (markObj (Sp k) ι).π :=
  IsProjective.of_finite _

end AlgebraicGeometry.SFT
