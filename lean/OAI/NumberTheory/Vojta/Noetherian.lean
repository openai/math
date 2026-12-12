module

public import Mathlib.AlgebraicGeometry.Noetherian

/-! Noetherian schemes of finite type -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta

public lemma isNoetherian_of_finiteType {X Y : Scheme} (p : X ⟶ Y)
    [IsLocallyNoetherian Y] [CompactSpace Y] [LocallyOfFiniteType p] [QuasiCompact p] :
    AlgebraicGeometry.IsNoetherian X :=
  { LocallyOfFiniteType.isLocallyNoetherian p,
    QuasiCompact.compactSpace_of_compactSpace p with }

end OAI.NumberTheory.Vojta
