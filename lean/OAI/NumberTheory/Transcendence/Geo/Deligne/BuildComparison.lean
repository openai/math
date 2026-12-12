module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.BettiDescent
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Zariski
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Proof of the comparison theorem

From:

* Betti descent, using excision (and ultimately resolution).
* Poincaré lemma.
* GAGA and the log restriction quasi-isomorphisms.
* Compactifications and Zariski devissage.

We also record the version of realization in each filtration degree.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo

open Deligne Analytic

variable {K : Type} [Field K] (s : K →+* ℂ)

namespace BuildComparison

lemma poincare (X : SchFT K) [Smooth X.π] :
    ((toHol s).app (op X)).Qiso :=
  (Form.holConst_qiso (X.pt (Sp.pt s))).rg


open DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  toHol
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  extend extendMap fullUnit
attribute [local instance] Cx.ScalarF.comp'
attribute [local semireducible]
  dR dRScalar dRunit dRF dRFScalar
  holExt holExtScalar holRealize holUnit holFil holFilScalar holFilRealize
attribute [local implicit_reducible] SnPair.openF dR dRScalar dRF dRFScalar holExt holExtScalar holFil holFilScalar

section

variable [Betti.AnRegular] [BettiExcision] [RatioBlowup] [ValDensity]

lemma via : (holVia s).Qiso := by
  rw [holVia, holUnit, ← fullUnit_naturality]
  have h : (restrictMap (toHol s)).Qiso := fun Y => poincare s Y.unop.U
  exact fun _ => (extendMap_qiso h _).comp (qiso_fullUnit_anGod s ℂ _)

lemma hol (X : SchFT K) [Smooth X.π] : ((holUnit s).app (op X)).Qiso :=
  (poincare s X).cancel_right (via s _)

end

variable [LogPurity] [LogComparison]

lemma basis (Y : SNC K) : ((NtoHol s).app (op Y.U)).HBC s :=
  NtoHol_hbc_of_LogHolOpen s Y (LogPurity.qiso s (op Y))

variable [RatioBlowup] [ValDensity]

lemma realize : (holRealize s).HBC s :=
  letI : CharZero K := s.charZero
  extendMap_hbc (a := restrictMap (NtoHol s))
    ⟨_, fun _ => N_isGE _⟩ ⟨_, fun _ => Hol_isGE s _⟩ (fun _ => basis s _)

omit [LogPurity] in
lemma realizeF (p : ℤ) : (holFilRealize s p).HBC s :=
  letI : CharZero K := s.charZero
  extendMap_hbc ⟨_, LogF_isGE p⟩ ⟨_, LogHolF_isGE s p⟩
    (LogComparison.hbc (.cut p) s)

variable [Betti.AnRegular] [BettiExcision]

include s in
lemma interior (Y : SNC K) : ((dRunit K).app (op Y.U)).Qiso :=
  ((basis s Y).qiso_iff (realize s (op Y.U)) (dRunit_linear _) (holUnit_linear s _)
    (congrArg (fun a => Cx.NatX.app a (op Y.U)) (holRealize_unit s).symm)).mpr
    (hol s Y.U)

include s in
lemma alg [Resolution] [TopSite.LocalSlice.{0,0}] (X : SchFT K) [Smooth X.π] :
    ((dRunit K).app (op X)).Qiso := by
  let : CharZero K := s.charZero
  refine openMV_N.smooth_qiso _ (mv_extend _).openMV ?_ X
  intro U h k
  obtain ⟨Y,rfl,-⟩ := SnPair.compactify U
  exact interior s Y

end BuildComparison

theorem DRComparison.assemblyStep [LogPurity] [LogComparison] [Resolution]
    [Betti.AnRegular] [BettiExcision] [TopSite.LocalSlice.{0,0}] [RatioBlowup] [ValDensity] :
    DRComparison where
  alg s := BuildComparison.alg s
  hol s := BuildComparison.hol s
  via s := BuildComparison.via s
  realize s := BuildComparison.realize s

theorem AnalyticFiltered.assemblyStep [LogPurity] [LogComparison] [Comparison]
    [RatioBlowup] [ValDensity] :
    AnalyticFiltered where
  openQ := LogPurity.qiso
  realizeF s := BuildComparison.realizeF s

end OAI.NumberTheory.Transcendence.Geo
