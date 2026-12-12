module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Lefschetz.Conj
public import OAI.NumberTheory.Transcendence.Geo.Log.Conjugation

/-! # Periods under conjugation

For conjugate embeddings s and t:

* Transporting the period map at s by the bridge conjB gives the complex
  conjugate (barB at t) of the period map at t.
* The bridge preserves weights and interchanges F with barF.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry


namespace OAI.NumberTheory.Transcendence

open Deligne Analytic

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.compareMap Geo.toHol Geo.holVia Geo.conjMap Geo.plottedConj
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cell.coh Cell.cohNat Cx.Hom.H Cell.betSh

variable {K : Type} [Field K] {s t : K →+* ℂ}
    (h : (Sp.pt s).conj = Sp.pt t)

namespace Geo

attribute [local implicit_reducible] SnPair.openF
attribute [local irreducible] extend extendMap fullUnit
attribute [local semireducible] dR holExt holRealize holUnit
attribute [local implicit_reducible] dR holExt


/-- Semilinear conjugation on holomorphic forms, extended by descent. -/
def holExtConj (h : (Sp.pt s).conj = Sp.pt t) : Cx.NatX (holExt t) (holExt s) :=
  extendMap (restrictMap (HolConj h))

lemma holExtConj_compare :
    (holExtConj h).comp (holRealize t) = holRealize s := by
  rw [holExtConj, holRealize, holRealize, ← extendMap_comp]
  exact congrArg (fun a => extendMap (restrictMap a)) (HolConj_compare h)

lemma holExtConj_unit :
    (holExtConj h).comp (holUnit t) = (holUnit s).comp (HolConj h) :=
  fullUnit_naturality _

/-- Semilinear conjugation on constant sheaf cochains. -/
def anGodConj (h : (Sp.pt s).conj = Sp.pt t) : Cx.NatX (anGod t ℂ) (anGod s ℂ) :=
  ((Betti.theoryPost (starRingEnd ℂ).toAddMonoidHom).whisker
    (SFT.anFunctor (Sp.pt s)).op).comp
    (.ofNatTrans (Functor.whiskerRight (NatTrans.op (SFT.anConjNat h))
      (Betti.sheafTheory ℂ)))

lemma holExtConj_via :
    (holExtConj h).comp (holVia t) = (holVia s).comp (anGodConj h) := by
  rw [holVia, holVia, ← Cx.NatX.comp_assoc, holExtConj_unit, Cx.NatX.comp_assoc,
    HolConj_toHol]
  exact (Cx.NatX.comp_assoc _ _ _).symm

end Geo

namespace Cell

open Geo

variable (X : Cell (SchFT K)) (i : ℤ)

lemma barB_conjB (x) :
    X.barB t i (X.conjB h ℂ i x) = X.conjB h ℂ i (X.barB s i x) :=
  X.coeffB_conjB h i _ x

lemma conjB_mem_W [ZigComparison] (R : Type) [Ring R] (w : ℤ) (x) :
    X.conjB h R i x ∈ X.W t R i w ↔ x ∈ X.W s R i w := by
  constructor
  · intro hx
    rw [← X.conjB_conjB h R i x]
    exact natS_mem_W _ hx
  · exact fun hx => natS_mem_W _ hx

lemma zig_barB_conjB {x : X.HB (Sp.pt s) ℂ i} {z} (hz : Zig x z) :
    Zig (X.barB t i (X.conjB h ℂ i x))
      ((X.cohNat (anGodConj (Scheme.pt.conj_symm h))).H i z) := by
  rw [anGodConj, cohNat_comp, Cx.Hom.comp_H]
  have g := (hz.nat (SFT.anConjNat (Scheme.pt.conj_symm h))).post
    (starRingEnd ℂ).toAddMonoidHom
  rw [Sites.Map.contra_id_eq] at g
  exact g

variable [Comparison]


lemma holBet_barB_conjB (x) :
    X.holBet t i (X.barB t i (X.conjB h ℂ i x)) =
      (X.cohNat (holExtConj (Scheme.pt.conj_symm h))).H i (X.holBet s i x) :=
  (X.holBet_eq t i
    (X.zig_barB_conjB h i ((ZigComparison.zigs X _ ℂ i).zig_betSh x))).trans
    (X.cohNat_H_square (holExtConj_via (Scheme.pt.conj_symm h)) i _).symm

lemma barB_conjB_period (x) :
    X.barB t i (X.conjB h ℂ i (X.period s i x)) = X.period t i x := by
  apply (X.holBet_bijective t i).injective
  rw [holBet_barB_conjB, via_period, via_period,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_comp, holExtConj_compare]

lemma conjB_period (x) :
    X.conjB h ℂ i (X.period s i x) = X.barB t i (X.period t i x) := by
  rw [← X.barB_conjB_period h i, barB_barB]

lemma barB_conjB_mem_F {p : ℤ} {x} (hx : x ∈ X.F s i p) :
    X.barB t i (X.conjB h ℂ i x) ∈ X.F t i p :=
  X.maps_F s i id ((X.barB t i).comp (X.conjB h ℂ i).toLinearMap)
    (fun _ => (X.barB_conjB_period h i _).symm) (fun _ g => g) hx


lemma conjB_mem_barF (p : ℤ) (x) :
    X.conjB h ℂ i x ∈ X.barF t i p ↔ x ∈ X.F s i p := by
  rw [mem_barF]
  refine ⟨fun hx => ?_, X.barB_conjB_mem_F h i⟩
  have e := X.barB_conjB_mem_F (Scheme.pt.conj_symm h) i hx
  rwa [← barB_conjB, barB_barB, conjB_conjB] at e

lemma conjB_mem_F (p : ℤ) (x) :
    X.conjB h ℂ i x ∈ X.F t i p ↔ x ∈ X.barF s i p := by
  rw [← X.conjB_mem_barF (Scheme.pt.conj_symm h), conjB_conjB]

end Cell

end OAI.NumberTheory.Transcendence
