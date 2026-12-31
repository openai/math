module

public import OAI.NumberTheory.Langlands.WireSys.Triple
public import OAI.NumberTheory.Langlands.Meter.Push

/-!
# Wire labels

Syntax for labels (meters in wire systems), with cylinder operations on them.

* `S.Label X T`: label on wire `X` valued in `T`.
* `m.cyl Y`, `m.lcyl X`: cylinder extensions; `m.iso e`: move along wire isomorphism.
* `m.cyl12 Z`, `m.cyl13 Y`: extend label to triple product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C]

/-- A measurable label on a wire. -/
abbrev WireSys.Label (S : WireSys C) (X : C) (T : Type*) [MeasurableSpace T] :=
  Meter (S.pred X) T

namespace Meter
variable {S : WireSys C} {X Y Z : C} {T : Type*} [MeasurableSpace T]

/-- Move label along wire isomorphism. -/
abbrev iso (m : S.Label X T) (e : IsoA X Y) : S.Label Y T :=
  m.push (S.rankIso e)

/-- Label on first position. -/
abbrev cyl (m : S.Label X T) (Y : C) : S.Label (X ⊗ₒ Y) T :=
  m.push (S.rankCyl Y)

/-- Label on second position. -/
abbrev lcyl (m : S.Label Y T) (X : C) : S.Label (X ⊗ₒ Y) T :=
  m.push (S.rankLCyl X)

/-- Label on positions 1,2. -/
abbrev cyl12 (m : S.Label (X ⊗ₒ Y) T) (Z : C) : S.Label (X ⊗ₒ Y ⊗ₒ Z) T :=
  m.push (S.rankCyl12 Z)

/-- Label on positions 1,3. -/
abbrev cyl13 (m : S.Label (X ⊗ₒ Z) T) (Y : C) : S.Label (X ⊗ₒ Y ⊗ₒ Z) T :=
  m.push (S.rankCyl13 Y)

end Meter

/-- Transport a label along an embedding. -/
abbrev WireSys.Emb.label {S T : WireSys C} (f : S.Emb T)
    {X : C} {G : Type*} [MeasurableSpace G] (m : S.Label X G) : T.Label X G :=
  m.push (f.rankHom X)

end OAI.NumberTheory.Langlands
