module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
public import OAI.NumberTheory.Langlands.HarmonicLaw
public import OAI.NumberTheory.Langlands.RankOne
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes.Copies
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes.LevelResult

/-! Grand RH, real and level modes.
Here `H` is to be the harmonic representation for the tower. `twistedFrom`
places the inverse of the source twist as a scalar on the target, giving
the same intertwining condition. The real table applies even without
centering; for centered inputs the Hom here is exactly the Hom into
the stationary space. `X` as in the manuscripts; coefficients are its dual. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Modes Module

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] (H : HilbRep (TimeGroup K))
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Harmonic specialization applicable to each `ZeLaw` clause of `Grand`
(both cusp cases via `.toZeLaw`). -/
structure HarmonicZe (D : EulerData F) (X : URep (ZF K ι)) : Prop where
  divisor : D.completedCentered.ord =
    EulerData.signedSpectrum (H.twistedMult (KF K ι) X) X.cl.dual.timeMult
  regularization : D.DeterminantEtaLaw (H.twistedMult (KF K ι) X) X.cl.dual.timeMult
  center : D.L.ord (1 / 2) = finrank ℂ ((H.resTime (KF K ι)).From X)
  dual (Y : URep (ZF K ι)) (he : Y.cl = X.cl.dual) :
    finrank ℂ ((H.resTime (KF K ι)).From Y) =
    finrank ℂ ((H.resTime (KF K ι)).From X)
  even (B : LinearMap.BilinForm ℂ X.Space)
    (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hi : ∀ g x y, B (X.act g x) (X.act g y) = B x y) :
    Even (finrank ℂ ((H.resTime (KF K ι)).From X))
  real : RealResult X.act (H.resTime (KF K ι)).rep

variable [HasCoeff K]

structure Grand : Prop extends Ze K ι where
  standard {n : ℕ} [NeZero n] (π : UCusp F n) :
    CuspZeLaw (π.pair (UCusp.trivial F)) (π.pairRootNumber (UCusp.trivial F))
      (coeff K ι π)
  standard_isobar (I : Isobar F) :
    ZeLaw (I.pair (.of (UCusp.trivial F))) (I.pairRootNumber (.of (UCusp.trivial F)))
      (I.coeff K ι)
  finite (X : URep (ZF K ι)) : FiniteDimensional ℂ ((H.resTime (KF K ι)).From X)
  finite_twisted (X : URep (ZF K ι)) (t : ℝ) :
    FiniteDimensional ℂ (H.twistedFrom (KF K ι) X t)
  harmonic {D : EulerData F} {ε : ℂˣ} {E : URep.Class (ZF K ι)}
    (z : ZeLaw D ε E) (X : URep (ZF K ι)) (h : X.cl = E.dual) :
    HarmonicZe H ι D X
  level : LevelResult (H.resTime (KF K ι))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
