module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Meter
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soak
import OAI.NumberTheory.Langlands.AFExact

/-!
# Length of an eye wire
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false
variable [Serre.Available.{0}]

lemma Slate.length (s : Slate f U m) :
    len _ s.full = len _ (meal U (f.lamp m) s.box) :=
  ((f.scales_see U).len_eq _).symm.trans ((len _).iso s.solo)

lemma Photo.once_monic (x : Photo f U m) : x.once.Monic :=
  ((f.scales_see U).exact.map_monic x.mono).seq x.solo.hom_monic

lemma Photo.length (x : Photo f U m) :
    len _ x.wire = (len _).sb x.once.range :=
  ((f.scales_see U).len_eq _).symm.trans ((len _).rk_monic x.once_monic).symm

variable [Db.Law] {F : Face} {O : Objective (f.years I) U F m} {g : Focus O}
variable {c : Seal.Mode} {τ : XP.Narrow (f.years I)} {k : ℚ}

lemma StarFinder.length (A : StarFinder f U F m c)
    {a : (f.bare U F m c).Scope} (i : a.Eye) :
    len _ (A.lens.wire i) = len _ (meal U (f.lamp m) (A.focus.rootSlate i).box) :=
  Slate.length (A.focus.rootSlate i)

lemma MoonFinder.length (B : MoonFinder f U F m c τ k) (x : Lens B.focus)
    {a : (f.paid U F m c τ k).Scope} (i : a.Eye) :
    len _ (x.wire i) = (len _).sb
      (((τ.office F k m).duo.hi i.fee).salad U i.w (B.focus.rootSlate i).box) :=
  (x.shot i).length.trans (congrArg (len _).sb (B.payload i.p x i.live))

lemma Lens.tag (ps : Perspective g) (x : Lens g)
    {a : O.Scope} (i : a.Eye) :
    len _ (x.wire i) = O.stickerPrice i.w i.fee := by
  have e : O.stickerPrice i.w i.fee = (g.euler i.p O.seed : ℂ).re :=
    congrArg Complex.re (ps.charge i O.seed)
  erw [e, Complex.ofReal_re, g.euler_gen _ _ i.live]
  exact ((f.scales_see U).len_eq _).symm.trans ((len _).iso (x.read i))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
