module

public import OAI.NumberTheory.Langlands.MoveFinite
public import OAI.NumberTheory.Langlands.MoveArch
public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.Ram.Herbrand
public import OAI.NumberTheory.Langlands.LocalDifferent
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension

/-!
# Laws of local parameters
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

/-- Upper numbering laws. -/
class FullLocalRam : Prop where
  proj {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : FinPlace F} (P : Prolong K ι v) (r) :
    (UpperRam.ram r).map ((LocalWeil.toGalois _).comp P.proj).toMonoidHom =
      AbsGal.upper v.Comp r
  extension [FullLocalBasic K] [FullLocalMoveFinite K]
      {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
      {v : FinPlace F} {P : Prolong K ι v}
      {w : FinPlace E} {Q : Prolong K ι' w}
      (b : LocalArc P Q) :
    UpperRam.Extension b.mapW (Ram.psi v.Comp w.Comp)
      (ramIndex v.Comp w.Comp) (diffExp v.Comp w.Comp)

/-- Compatibility laws for all local presentations (not including
Picard and contact laws). -/
class FullLocalLaws : Prop extends
    FullLocalBasic K, FullLocalMoveFinite K, FullLocalMoveArch K, FullLocalRam K

variable {K} [FullLocalLaws K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

theorem LocalArc.extension_mapW :
    UpperRam.Extension b.mapW (Ram.psi v.Comp w.Comp)
      (ramIndex v.Comp w.Comp) (diffExp v.Comp w.Comp) :=
  FullLocalRam.extension b

end OAI.NumberTheory.Langlands
