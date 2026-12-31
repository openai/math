module

public import OAI.NumberTheory.Langlands.Prolong
public import OAI.NumberTheory.Langlands.UpperRam
public import OAI.NumberTheory.Langlands.SU2Basic
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic

/-!
# Local parameters: data

Basic shared interface for the output of Paper 2 Theorem 25.1.1. This file is only the data, not their laws or construction.
All local data use a prolongation at a finite or infinite place.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Langlands
open _root_.NumberField

/-- A presentation by W-tilde × SU(2) at one finite place. -/
structure FinitePlaceModel
    (L : Type) [NontriviallyNormedField L] [LocalFld L]
    (Z : Type) [Group Z] [TopologicalSpace Z] where
  /-- The extended Weil group. -/
  W : Type
  [grp : Group W]
  [top : TopologicalSpace W]
  [wd : WeilDegree W]
  [ram : UpperRam W]
  [t2 : T2Space W]
  [second : SecondCountableTopology W]
  [locallyCompact : LocallyCompactSpace W]
  [measurable : MeasurableSpace W]
  [borel : BorelSpace W]
  /-- Projection to the usual Weil group. -/
  proj : W →ₜ* LocalWeil L
  /-- Presentation of the stabilizer. -/
  loc : W × SU2 →ₜ* Z

namespace FinitePlaceModel
attribute [instance] grp top wd ram t2 second locallyCompact measurable borel
end FinitePlaceModel

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Local presentations of stabilizers in field motion groups. Data; not the laws. -/
class FullLocal where
  finite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : FinitePlaceModel v.Comp (ZF K ι)
  infinite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v) : LocalWeil v.Comp →ₜ* ZF K ι

namespace Prolong
variable {K} [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

section
variable {v : FinPlace F} (P : Prolong K ι v)

/-- The local extended Weil group at a finite place. -/
abbrev W : Type := (FullLocal.finite P).W

/-- Its projection to the usual local Weil group. -/
def proj : P.W →ₜ* LocalWeil v.Comp := (FullLocal.finite P).proj

/-- The map presenting the stabilizer. -/
def locFin : P.W × SU2 →ₜ* ZF K ι := (FullLocal.finite P).loc

/-- The map on the extended Weil group alone. -/
def locW : P.W →ₜ* ZF K ι :=
  P.locFin.comp ⟨MonoidHom.inl .., continuous_id.prodMk continuous_const⟩

theorem locW_apply (x) : P.locW x = P.locFin (x, 1) := rfl

/-- The map on SU(2) alone. -/
def locSU : SU2 →ₜ* ZF K ι :=
  P.locFin.comp ⟨MonoidHom.inr .., continuous_const.prodMk continuous_id⟩

theorem locSU_apply (u) : P.locSU u = P.locFin (1, u) := rfl

end

/-- The local map at an infinite place. -/
def locInf {v : InfinitePlace F} (P : Prolong K ι v) :
    LocalWeil v.Comp →ₜ* ZF K ι := FullLocal.infinite P

end Prolong
end OAI.NumberTheory.Langlands
