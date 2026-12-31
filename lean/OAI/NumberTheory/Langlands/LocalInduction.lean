module

public import OAI.NumberTheory.Langlands.Induct
public import OAI.NumberTheory.Langlands.EulerBasic
public import OAI.NumberTheory.Langlands.FRep.Continuity
public import OAI.NumberTheory.Langlands.IndFiniteAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionLocalAPI
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Euler data of induction (fc:contact:induction)
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

/-- Relative discriminant exponent, via the different. -/
def FinPlace.relDiscrExp (v : FinPlace F) (f : F →+* E) : ℕ :=
  ∑ w ∈ v.over f, resDegree v.Comp w.Comp * diffExp v.Comp w.Comp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

namespace Param

/-- Compatibility of Euler data under induction.
Includes place-by-place polynomials (see `Param.euler_eq`) and conductor exponents.
The archimedean shift and conductor compatibilities are in `EulerData.IsInduction`. -/
structure InductionFormula (Y : Param (ZF K ι)) (f : F →+* E) (X : Param (ZF K ι')) : Prop where
  induction : Y.fullEuler.IsInduction f X.fullEuler
  polynomial (v : FinPlace F) : (Y.fullFamily.finite v).euler = ∏ w ∈ v.over f,
    (X.fullFamily.finite w).euler.comp (Polynomial.X ^ resDegree v.Comp w.Comp)
  artin (v : FinPlace F) : (Y.fullFamily.finite v).artin =
    v.relDiscrExp f * (X.dim : ℝ) +
    ∑ w ∈ v.over f, resDegree v.Comp w.Comp * (X.fullFamily.finite w).artin

variable [FullLocalLaws K]

variable [ExtensionAPI]
  (X : Param (ZF K ι')) (a : MotionArc K ι ι')

theorem _root_.OAI.NumberTheory.Langlands.LocalArc.indFinite_mapW {v : FinPlace F} {P : Prolong K ι v} {w : FinPlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) : IndFinite v.Comp w.Comp b.mapW :=
  b.extension_mapW.indFinite b.g.base b.continuous
    (by rw [P.q_eq, v.resCard_comp]) (by rw [Q.q_eq, w.resCard_comp])

theorem fullFamily_ind : (X.ind a.map).fullFamily.IsInduction a.f.base X.fullFamily :=
  X.fullFamily_ind_aux a (fun b => b.indFinite_mapW)

variable [PrimeDistribution K] [ParamFamily.InductionTheory]

theorem fullEuler_ind : (X.ind a.map).fullEuler.IsInduction a.f.base X.fullEuler :=
  ParamFamily.isInduction_euler (X.fullFamily_ind a)
    (fullFamily_compatibleDim _) (fullFamily_compatibleDim _)
    (fullFamily_almostUnramified _) (fullFamily_almostUnramified _)
    (q_stdW K _) (q_stdW K _)

variable [ParamFamily.InductionLocalAPI]

theorem inductionFormula_ind : (X.ind a.map).InductionFormula a.f.base X where
  induction := X.fullEuler_ind a
  polynomial := (X.fullFamily_ind a).euler_poly (q_stdW K _) (q_stdW K _)
  artin v := by
    rw [FinPlace.relDiscrExp]
    push_cast
    exact (X.fullFamily_ind a).artin (fullFamily_compatibleDim _) (fullFamily_compatibleDim _)
      (X.dim_ind_motion a) v

/-- In manuscript conventions. -/
theorem inductionFormula_dual_ind : (X.ind a.map).dual.InductionFormula a.f.base X.dual := by
  rw [dual_ind]
  exact X.dual.inductionFormula_ind a

theorem inductionFormula_of_rep (V : FRep ℂ (ZF K ι')) (h : V.IsContinuous) :
    let W := V.ind a.map.toMonoidHom
    let hw : W.IsContinuous := h.ind a.map_isOpenEmbedding
    InductionFormula (W.toParam hw).dual a.f.base (V.toParam h).dual := by
  dsimp only
  have hg : GoodInd a.map := ⟨a.map_isOpenEmbedding, inferInstance⟩
  rw [FRep.toParam_ind hg h]
  exact inductionFormula_dual_ind _ _

end OAI.NumberTheory.Langlands.Param
