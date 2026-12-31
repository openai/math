module

public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.Jordan.SemisimpleAt
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Frobenius semisimplicity test

P7 FS:reduction:criterion (i)↔(ii), in abstract WD language.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

/-- Test Frobenius semisimplicity by blocks at 1 in the adjoint. -/
class FssCriterion : Prop where
  fss_iff_ad_coinv {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD k W) {g : W} (hg : deg g ≠ 0) :
    D.Fss ↔ Jordan.SemisimpleAt ((D.tensor D.dual).coinv.ρ g) 1
  fss_iff_ad_ker {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD k W) {g : W} (hg : deg g ≠ 0) :
    D.Fss ↔ Jordan.SemisimpleAt ((D.tensor D.dual).ker.ρ g) 1

export FssCriterion (fss_iff_ad_coinv fss_iff_ad_ker)

end OAI.NumberTheory.Langlands.WD
