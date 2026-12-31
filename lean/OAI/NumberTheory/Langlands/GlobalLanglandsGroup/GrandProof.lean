module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Grand
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ze.Standard
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.XParity

/-! Grand RH with harmonic and real multiplicities. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Modes HeckeLFunctions EulerData TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] (H : Harmonic K)
  [HarmonicLaw H.toHilbRep] [EulerBounds K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

private theorem harmonicZe (spec : SpectralAnalyticTheorem)
    {D : EulerData F} {ε : ℂˣ} (X : URep (ZF K ι))
    (z : ZeLaw D ε X.cl.dual) : HarmonicZe H.toHilbRep ι D X where
  divisor := z.divisor _ (HarmonicLaw.spectrum X)
  regularization := z.regularization _ (HarmonicLaw.spectrum X)
  center := by rw [z.euler]; exact HarmonicLaw.center_L _ spec X
  dual Y he := ((H.resTime (KF K ι)).from_dual H.quat (fun g => H.commute (incl _ g))
    X Y (by
      rw [← FRep.cl_eq_iff, FRep.cl_dual]
      exact congrArg URep.Class.toClass he.symm)).symm
  even B hs hn hi := (H.resTime (KF K ι)).from_even H.quat (fun g => H.commute (incl _ g))
    X B hs.eq (LinearMap.ker_eq_bot.mp hn.ker_eq_bot) hi
  real := by
    have := HarmonicLaw.finite_from H.toHilbRep (KF K ι) X
    exact realResult _ _ (fun g => H.unitary (incl _ g))
      ⟨.mk H.quat.actJ.toLinearEquiv (fun g => LinearMap.ext (H.commute (incl _ g))), H.quat.J_I⟩

theorem grand [HasCoeff K] [HasPicard K] [WeakCorr K] [TwistCorr K]
    [SecondCountableTopology K] (z : Ze K ι) (spec : SpectralAnalyticTheorem) :
    Grand H.toHilbRep ι where
  toZe := z
  standard := z.standard_cusp
  standard_isobar := z.standard
  finite := HarmonicLaw.finite_from _ _
  finite_twisted := HarmonicLaw.finite _
  harmonic {D ε E} h X he :=
    harmonicZe H spec (ε := ε) X (by rw [he, URep.Class.dual_dual]; exact h)
  level := levelResult _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
