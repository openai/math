module
public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.Param.SpDefs
public import OAI.NumberTheory.Langlands.ParamArchDefs

/-!
# Steinberg input, in global parameter language

Consequence needed here of P8 `lem:steinberg` and P6 automorphic correspondence.
No need to normalize away the twisting character on the Steinberg component.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField

class HasSt (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] : Prop where
  exists_st (e : ClosureHom ℚ ℚ) (v : FinPlace ℚ) :
    ∃ (P : Param (ZF K e)) (L : Param (LocalWeil v.Comp)),
      L.dim = 1 ∧ P.locFin v = L.sp 1 ∧
      ∀ w : InfinitePlace ℚ, P.locInf w = (ArchBlock.plane 2 0).param w.Comp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
