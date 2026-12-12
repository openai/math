module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-! # Specifications: affine geometry

* `EqnsAPI` for equations `Eqns R ι`, quotient ring `E.Ring`, affine
  presentations `AP R`.
* `ViewAPI`: given a finite presentation (`v : RingView φ`) of
  `φ : R →+* S`, work with `v.spec` (Spec S as an R-scheme),
  `v.post X` (S-scheme viewed over R). Need data of R, S, φ as well
  (`getE v` is just data of generators and relations).
  * The scheme `v.spec` provides a convenient way of working directly
    with some explicit type S (a quotient ring, localization, etc.).
    The API includes effectiveness of passing between elements
    of S and global sections (`v.global`), and taking Spec of
    morphisms of rings.
  * Useful examples: `RingView.poly R`, `RingView.away x`.
  * When working with `RingView.postFunctor` it may be useful to
    use `attribute [local implicit_reducible] RingView.postFunctor`.
* `AffineAPI`: e.g. semidecide affineness, present an affine
  scheme explicitly, find an affine atlas.

Also an `eff` rule for `SFT.liftBC` (from mapData).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Lifting to a base change -/

lemma AGFrame.graph_liftBC {R S : Type} [CommRing R] [CommRing S]
    (X : SchFT R) [AGFrame X] (Y : SchFT S) [AGFrame Y]
    (u : Sp R ⟶ Sp S) (f : X.X ⟶ Y.X) (h : f ≫ Y.π = X.π ≫ u) :
    graph (X := X) (Y := Y.baseChange u) (liftBC u f h) = mapGraph X Y f := by
  apply PP.pred_ext
  intro A _ _ ρ a
  simp only [graph, mapGraph, baseChange_names, ← Scheme.pt.pt_comp, liftBC_hom]
  rfl

@[effect] lemma eff_liftBC :
    Can (ALL (R S : Type) [CommRing R] [CommRing S] [ERep R]
          (X : SchFT R) [AGFrame X] (Y : SchFT S) [AGFrame Y]
          (u : Sp R ⟶ Sp S) (f : X.X ⟶ Y.X) (h : f ≫ Y.π = X.π ≫ u),
      mapData X Y f ⟶ₑ getE (liftBC u f h : X ⟶ Y.baseChange u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ e
  eff_rep
  rw [AGFrame.graph_liftBC]
  eff_apply e


/-! ## Equations -/

class EqnsAPI : Prop where
  eqns : Can (ERING R, EFIN ι,
    enumerate (Eqns R ι) ∧ₑ semiEqE (Eqns R ι))
  ring : Can (ERING R, EFIN ι, INPUT E : Eqns R ι,
    getE E.ideal ∧ₑ enumRing E.Ring ∧ₑ
    getE E.quot ∧ₑ getE E.base ∧ₑ getE E.gen)
  solves : Can (ERING R, ALL (A : Type) [CommRing A] [ERep A], enumRing A ⟶ₑ
    EFIN ι, INPUT (E : Eqns R ι) (ρ : R →+* A) (a : ι → A),
      (semi (E.Solves ρ a) ∧ₑ ALL h, getE (E.lift ρ a h)))
  ap : Can (ERING R, enumerate (AP R) ∧ₑ semiEqE (AP R))

namespace EqnsAPI
attribute [effect] eqns ring solves ap
end EqnsAPI

namespace EqnsEff

local macro "RING " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

@[effect] lemma mk :
    Can (RING R, ALL (ι : Type) [ERep ι],
      INPUT L, getE (Eqns.mk L : Eqns R ι)) := by
  eff_intro _ _ _ _ _ (L, h)
  eff_apply h

@[effect] lemma rels :
    Can (RING R, ALL (ι : Type) [ERep ι],
      INPUT E : Eqns R ι, getE E.rels) := by
  eff_intro _ _ _ _ _ (E, h)
  eff_apply h

@[effect] lemma ap_mk :
    Can (RING R, INPUT (n : ℕ) (E : Eqns R (Fin n)), getE (AP.mk n E)) := by
  eff_intro _ _ _ (n, hn) (E, h)
  eff_split
  · eff_apply hn
  · eff_apply h

@[effect] lemma ap :
    Can (RING R, INPUT P : AP R, getE P.n ∧ₑ getE P.eqns) := by
  eff_intro _ _ _ (P, h)
  eff_apply h

@[effect] lemma view_mk :
    Can (RING R, RING S, ALL φ : R →+* S,
      INPUT (P : AP R) (gen : Fin P.n → S), ALL sol lift ext,
        getE (RingView.mk P gen sol lift ext : RingView φ)) := by
  eff_intro _ _ _ _ _ _ _ (P, h) (gen, hg) _ _ _
  eff_split
  · eff_apply h
  · eff_apply hg

@[effect] lemma view :
    Can (RING R, RING S, ALL φ : R →+* S, INPUT v : RingView φ,
      getE v.toAP ∧ₑ getE v.gen) := by
  eff_intro _ _ _ _ _ _ _ (v, h)
  eff_apply h

end EqnsEff

/-! ## More typed wrappers -/

section
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

namespace RingView
variable {φ : R →+* S} (v : RingView φ)

@[implicit_reducible]
def global : S ≃+* Γ(v.spec.X, ⊤) := Sp.global

@[implicit_reducible]
def atPoint (x : v.spec.X.pt A) : S →+* A := x.toRingHom

/-- Adjoint equivalence. For the forward direction, one can more simply
pull back global sections (`v.global`). -/
@[implicit_reducible]
def adj (X : Scheme.{0}) : (X ⟶ v.spec.X) ≃ (S →+* Γ(X, ⊤)) :=
  Sp.adj

end RingView

@[implicit_reducible]
def AP.global (P : AP R) : P.eqns.Ring ≃+* Γ(P.obj.X, ⊤) := Sp.global

end

local macro "VIEW " R:ident ppSpace S:ident ppSpace φ:ident ppSpace v:ident ", " t:term : term =>
  `(ERING $R $S, INPUT ($φ:ident : $R →+* $S) ($v:ident : RingView $φ), $t)

class ViewAPI : Prop where
  iso : Can (VIEW R S φ v, getE v.iso)
  lift : Can (VIEW R S φ v, ALL (A : Type) [CommRing A] [ERep A], ringOps A ⟶ₑ
    INPUT (ρ : R →+* A) (a : Fin v.n → A), ALL h,
      getE (v.lift ρ a h))

  poly : Can (ERING R, getE (RingView.poly R))
  away : Can (ERING R, INPUT x : R, getE (RingView.away x))
  taut : Can (ERING R, INPUT P : AP R, getE (RingView.taut P))

  -- Compose presentations (manual)
  compose : Can (VIEW R S φ _v, ERING T, INPUT (ψ : S →+* T) (_w : RingView ψ),
    FIND _u : RingView (ψ.comp φ), True)

  -- The framed spectrum
  spec : Can (VIEW R S φ v,
    schemeData v.spec ∧ₑ
    fullMapData (base (Sp S)) v.spec (𝟙 (Sp S)) ∧ₑ
    fullMapData v.spec (base (Sp S)) (𝟙 (Sp S)))
  map : Can (VIEW R S φ v, VIEW T A ψ w,
    INPUT χ : A →+* S, fullMapData v.spec w.spec (Sp.map χ))
  global : Can (VIEW R S φ v,
    getE v.global ∧ₑ (INPUT x : S, regData v.spec ⊤ (Sp.raw x)))
  point : Can (VIEW R S φ v, ERING A,
    INPUT ρ : S →+* A, pointData v.spec (Sp.pt ρ))
  atPoint : Can (VIEW R S φ v, ERING A, ALL x : v.spec.X.pt A,
    pointData v.spec x ⟶ₑ getE (v.atPoint x))
  adj : Can (VIEW R S φ v, ERING A, ESCH A X,
    ALL f, fullMapData X v.spec f ⟶ₑ getE (v.adj X.X f))
  adjSymm : Can (VIEW R S φ v, ERING A, ESCH A X,
    INPUT g, fullMapData X v.spec ((v.adj X.X).symm g))

  -- Viewing the same scheme over a different base
  post : Can (VIEW R S φ v, ESCH S X,
    schemeData (v.post X) ∧ₑ getE (v.postπ X) ∧ₑ
    fullMapData X (v.post X) (𝟙 X.X) ∧ₑ
    fullMapData (v.post X) X (𝟙 X.X))
  postHom : Can (VIEW R S φ v, ESCH S X Y,
    INPUT f : X ⟶ Y, getE (v.postHom f))

namespace ViewAPI
attribute [effect] iso lift poly away taut spec map global point atPoint adj adjSymm post postHom
end ViewAPI

@[effect] lemma eff_postFunctor [ViewAPI] :
    Can (VIEW R S φ v, ESCH S X,
      schemeData (v.postFunctor.obj X) ∧ₑ
      fullMapData X (v.postFunctor.obj X) (𝟙 X.X) ∧ₑ
      fullMapData (v.postFunctor.obj X) X (𝟙 X.X) ∧ₑ
      (ESCH S Y, INPUT f : X ⟶ Y, getE (v.postFunctor.map f))) := by
  eff_intro _ _ _ _ _ S _ _ _ _ _ v X _ _
  eff_change
    schemeData (v.post X) ∧ₑ
    fullMapData X (v.post X) (𝟙 X.X) ∧ₑ
    fullMapData (v.post X) X (𝟙 X.X) ∧ₑ
    (ESCH S Y, INPUT f : X ⟶ Y, getE (v.postHom f))
  eff

@[effect] lemma eff_postDiagram [ViewAPI] :
    Can (VIEW R S φ v, ECAT J, EDIAG J S F, diagramData (F ⋙ v.postFunctor)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ v _ _ _ _ _ F _ _
  eff_split
  · eff_intro i
    eff_change schemeData (v.post (F.obj i))
    eff
  · eff_intro _ _ f
    eff_change getE (v.postHom (F.map f))
    eff

class AffineAPI : Prop where
  affine : Can (ERING R, ESCH R X, semi (IsAffine X.X))
  affineOpen : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, semi (IsAffineOpen U))
  affineOpens : Can (ERING R, ESCH R X, enumerate X.X.affineOpens)
  affineHom : Can (ERING R, ESCH R X Y,
    INPUT f : X ⟶ Y, semi (IsAffineHom f.hom))

  -- Affine presentations
  obj : Can (ERING R, INPUT P : AP R,
    schemeData P.obj ∧ₑ getE P.global ∧ₑ
    fullMapData P.obj (base (Sp P.eqns.Ring)) (𝟙 P.obj.X) ∧ₑ
    fullMapData (base (Sp P.eqns.Ring)) P.obj (𝟙 P.obj.X))
  coord : Can (ERING R, INPUT (P : AP R) (U : P.obj.X.Opens) (i : Fin P.n),
    regData P.obj U (P.coord i))
  hom : Can (ERING R A, INPUT P : AP R, ALL x : P.obj.X.pt A,
    pointData P.obj x ⟶ₑ (getE (P.hom x) ∧ₑ getE (P.atPt x)))
  point : Can (ERING R A, INPUT (P : AP R) (φ : P.eqns.Ring →+* A),
    pointData P.obj (Sp.pt φ))
  space : Can (ERING R, INPUT n, getE (AP.space R n))

  -- Charts
  charts : Can (ERING R, ESCH R X, enumerate (AGChart X))
  atlases : Can (ERING R, ESCH R X, enumerate (AGAtlas X))

  -- Describing an affine scheme by its global sections
  isoSpec : Can (ERING R, ESCH R X, ALL [IsAffine X.X],
    fullMapData X (base (Sp Γ(X.X, ⊤))) X.X.isoSpec.hom ∧ₑ
    fullMapData X (base (Sp Γ(X.X, ⊤))) X.X.toSpecΓ ∧ₑ
    fullMapData (base (Sp Γ(X.X, ⊤))) X X.X.isoSpec.inv)
  view : Can (ERING R, ESCH R X, ALL [IsAffine X.X],
    FIND _v : RingView (Sp.adj X.π), True)
  viewMap : Can (ERING R, ESCH R X Y, ALL [IsAffine X.X] [IsAffine Y.X],
    INPUT f : X ⟶ Y, FIND _v : RingView f.hom.appTop.hom, True)
  ofAppTop : Can (ERING R S, ESCH R X, ESCH S Y, ALL [IsAffine Y.X] (f : X.X ⟶ Y.X),
    getE f.appTop ⟶ₑ fullMapData X Y f)

namespace AffineAPI
-- view/viewMap are for eff_obtain. ofAppTop is for eff_apply.
attribute [effect] affine affineOpen affineOpens affineHom obj coord hom point space charts atlases isoSpec
end AffineAPI

-- Useful when working with the spectrum of Γ(X, ⊤).
scoped instance (priority := low) noetherian_gamma (X : Scheme.{0}) [IsAffine X]
    [IsLocallyNoetherian X] : IsNoetherianRing Γ(X, ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨_, isAffineOpen_top X⟩

namespace ChartEff

local macro "SCH " X:ident ", " t:term : term =>
  `(ALL (R : Type) [CommRing R] [ERep R] ($X:ident : SchFT R) [AGFrame $X], $t)

@[effect] lemma chart_mk :
    Can (SCH X, INPUT P, INPUT f, ALL h, getE (@AGChart.mk _ _ X P f h)) := by
  eff_intro _ _ _ _ _ (P, h) (f, hf) _
  eff_split
  · eff_apply h
  · eff_apply hf

@[effect] lemma chart :
    Can (SCH X, INPUT c : AGChart X, getE c.P ∧ₑ getE c.f) := by
  eff_intro _ _ _ _ _ (c, h)
  eff_apply h

@[effect] lemma atlas_mk :
    Can (SCH X, INPUT n, INPUT chart, ALL h, getE (AGAtlas.mk n chart h : AGAtlas X)) := by
  eff_intro _ _ _ _ _ (n, hn) (chart, hc) _
  eff_split
  · eff_apply hn
  · eff_apply hc

@[effect] lemma atlas :
    Can (SCH X, INPUT a : AGAtlas X, getE a.n ∧ₑ getE a.chart) := by
  eff_intro _ _ _ _ _ (a, h)
  eff_apply h

@[effect] lemma chart_open [AffineAPI] [SubAPI] :
    Can (ERING R, ESCH R X, INPUT c : AGChart X, getE c.U) := by
  unfold AGChart.U
  eff

end ChartEff

end OAI.NumberTheory.Transcendence.Effective
