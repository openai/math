module

public import OAI.NumberTheory.ShaFiniteness.FS.Tie

/-!
# Slot masks

Tests available in the slot. We only generate from the fine
sublattice, not its completion; operator arguments use branchwise
rational admissibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS

open OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] (S : FS D) (s : S.menu)

inductive Mask : (S.slot s).obj.Cut → Prop
  | bot : Mask ⊥
  | top : Mask ⊤
  | view {X} (h : S.Fine X) : Mask (S.view s X)
  | ker (t : S.menu) (h : t.val.Thin s.val) : Mask (S.res s t).ker
  | inf {X Y} (hx : Mask X) (hy : Mask Y) : Mask (X ⊓ Y)
  | sup {X Y} (hx : Mask X) (hy : Mask Y) : Mask (X ⊔ Y)
  | map {X} {T : D.Bop} (h : Mask X) (r : T.Rat) : Mask (((S.slot s).act T).map X)
  | comap {X} {T : D.Bop} (h : Mask X) (r : T.Rat) : Mask (((S.slot s).act T).comap X)

end OAI.NumberTheory.ShaFiniteness.FS
