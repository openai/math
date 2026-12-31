module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Coeff
public import OAI.NumberTheory.Langlands.LocalEuler

/-! Stillness (stationarity on pure time); vanishing eta residue. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable {ι} in
@[expose] def Still (X : URep.Class (ZF K ι)) : Prop :=
  ∀ t, X.char (t,1) = X.dim

variable (K) [Stabilizers K] [FullLocal K] [HasCoeff K]

structure Centering : Prop where
  coeff (I : Isobar F) (h : ∀ p ∈ I, p.cusp.Centered) :
    Still (I.coeff K ι)
  dual {X : URep.Class (ZF K ι)} : Still X → Still X.dual
  mul {X Y : URep.Class (ZF K ι)} : Still X → Still Y → Still (X * Y)
  fixed {X : URep (ZF K ι)} : Still X.cl → ∀ t, X.act (t,1) = 1
  shifts {X : URep.Class (ZF K ι)} : Still X → (X.euler.shifts.map Complex.im).sum = 0

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
