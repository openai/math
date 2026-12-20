module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Etale
public import OAI.NumberTheory.Transcendence.Et.RelativeFiber
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.SFT (XHom)
open Function (Injective Surjective Bijective)
open Et (SchPair)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V} {w : S ⟶ V}
variable {X : SFT S} {Y : SFT T} {Z : SFT V}
variable {f : XHom u X Y} {g : XHom v Y Z} {k : XHom w X Z}
variable {M : X.CModel} {N : Y.CModel} {L : Z.CModel}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-! ### Ambient supports -/

abbrev pair (U : S.Opens) : SchPair where
  X := S
  boundary := (U : Set S)ᶜ
  closed := U.isOpen.isClosed_compl

/-- Interior in a compactification. -/
abbrev core (M : X.CModel) : M.P.X.Opens := M.j.hom.opensRange

abbrev wall (M : X.CModel) : SchPair := pair (core M)

lemma boundary (M : X.CModel) : Set.range M.b.hom = (wall M).boundary := by
  change _ = (Set.range M.j.hom)ᶜ
  rw [M.pair.range,compl_compl]

abbrev wallMap (a : M.Ext N f) : (wall M).Hom (wall N) :=
  ⟨a.p.hom, by
    rw [← boundary, ← boundary, a.range_b]
    exact fun _ h => h⟩

/-- Compact cochain complex at a compactification. Étale Godement on
extension by zero from the interior. -/
abbrev C (R : Type) [CommRing R] (M : X.CModel) : Cx.{1} :=
  ((wall M).F R).Rsections

namespace C

lemma isGE (R : Type) [CommRing R] (M : X.CModel) :
    (C R M).IsGE 0 :=
  ((wall M).sub R).isGE_cx (Et.coeff_isGE R _) |>.Rsections

/-- Coefficient change. -/
def post (r : R →+ R') (M : X.CModel) : C R M ⟶ₖ C R' M :=
  ((wall M).postMap r).rg

/-- Pull along arrow of compactifications. -/
def pull (R : Type) [CommRing R] (a : M.Ext N f) : C R N ⟶ₖ C R M :=
  ((wallMap a).arrow R).rg

lemma post_id (R : Type) [CommRing R] (M : X.CModel) :
    post (.id R) M = Cx.Hom.id _ :=
  CxSh.Hom.rg_id

lemma post_comp (s : R' →+ R'') (r : R →+ R') (M : X.CModel) :
    post (s.comp r) M = (post s M).comp (post r M) := by
  rw [post, post, post, ← CxSh.Hom.rg_comp]
  rfl

lemma post_zero (M : X.CModel) :
    post (0 : R →+ R') M = 0 := by
  rw [post, show (wall M).postMap (0 : R →+ R') = 0 from by ext; rfl, CxSh.Hom.rg_zero]

lemma post_add (r s : R →+ R') (M : X.CModel) :
    post (r + s) M = post r M + post s M := by
  rw [post, post, post, ← CxSh.Hom.rg_add]
  rfl

variable (R)

lemma pull_refl (M : X.CModel) : pull R M.refl = Cx.Hom.id _ := by
  rw [pull, show wallMap M.refl = _ from SchPair.Hom.ext (y := (wall M).id) rfl,
      SchPair.Hom.arrow_id, CxSh.Arrow.rg_id]

lemma pull_comp (a : M.Ext N f) (b : N.Ext L g) (c : M.Ext L k)
    (h : a.p.hom ≫ b.p.hom = c.p.hom) :
    (pull R a).comp (pull R b) = pull R c := by
  have e : wallMap c = (wallMap a).trans (wallMap b) :=
    SchPair.Hom.ext h.symm
  rw [pull, pull, pull, e, SchPair.Hom.arrow_trans, CxSh.Arrow.rg_comp]

variable {R}

lemma post_pull (r : R →+ R') (a : M.Ext N f) :
    (post r M).comp (pull R a) = (pull R' a).comp (post r N) := by
  rw [post, post, pull, pull, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
      ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
  exact congrArg CxSh.Arrow.rg
    (CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _)

end C

/-! ### Coefficient SES -/

lemma bang_shortExact (P : SchPair)
    {A : CxSh (EtSite P.X)} {B : CxSh (EtSite P.X)} {D : CxSh (EtSite P.X)}
    {a : A.Hom B} {b : B.Hom D} (h : CxSh.ShortExact a b)
    (ma : a.MapsTo (P.bangSub A) (P.bangSub B))
    (mb : b.MapsTo (P.bangSub B) (P.bangSub D)) :
    CxSh.ShortExact (a.restrict ma) (b.restrict mb) := by
  intro p
  refine ⟨fun i _ _ e => Subtype.ext ((h p).inj i (congrArg Subtype.val e)),
          fun i x => ⟨fun hx => ?_, ?_⟩, fun i z => ?_⟩
  · obtain ⟨y,hy⟩ := ((h p).exact i x.val).mp (congrArg Subtype.val hx)
    refine ⟨⟨y,fun off => ?_⟩, Subtype.ext hy⟩
    exact (h p).inj i (hy.trans ((x.property off).trans (map_zero _).symm))
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((h p).zero y.val)
  · by_cases e : p.center ∈ P.interior
    · obtain ⟨y,hy⟩ := (h p).surj i z.val
      exact ⟨⟨y,fun off => (off e).elim⟩, Subtype.ext hy⟩
    · exact ⟨0,(map_zero _).trans (Subtype.ext (z.property e).symm)⟩

namespace C

lemma shortExact_post (M : X.CModel) {r : R →+ R'} {s : R' →+ R''}
    (hr : Injective r) (h : Function.Exact r s) (hs : Surjective s) :
    Cx.ShortExact (post r M) (post s M) :=
  CxSh.ShortExact.rg (bang_shortExact (wall M)
    (a := Et.coeffPost _ r) (b := Et.coeffPost _ s)
    (fun _ => Cx.single.shortExact_map 0 r s hr h hs) _ _)

/-! ### Fiber comparison -/

/-- The map to the relative fiber, via ambient with zero nullhomotopy. -/
def fiber (R : Type) [CommRing R] (M : X.CModel) :
    C R M ⟶ₖ Cx.fiber (Et.pull R M.b.hom) :=
  (wall M).toFiber R _ (boundary M)

lemma fiber_post (r : R →+ R') (M : X.CModel) :
    (fiber R' M).comp (post r M) =
      (Cx.fiber.map _ _ (Et.post_pull r M.b.hom).symm).comp (fiber R M) :=
  SchPair.toFiber_post (boundary M) r

variable (R)

lemma fiber_pull (a : M.Ext N f) :
    (fiber R M).comp (pull R a) =
      (Cx.fiber.map (Et.pull R a.p.hom) (Et.pull R a.d.hom)
        (by rw [← Et.pull_comp, ← Et.pull_comp, a.boundary])).comp
        (fiber R N) :=
  SchPair.Hom.toFiber_map R (boundary M) (boundary N) (wallMap a) a.d.hom a.boundary.symm

variable [CompactSupports.EtSetup.{0}]
attribute [local instance] CompactSupports.EtSetup.ibc

lemma qiso_fiber (M : X.CModel) : (fiber R M).Qiso :=
  (wall M).qiso_toFiber R _ (boundary M)

variable [Finite R]

lemma fiber_level (a : M.Ext N f) :
    (fiber R M).comp (pull R a) =
      ((CompactSupports.etBC u R).level a).comp (fiber R N) :=
  fiber_pull R a

lemma qiso_ref {N : X.CModel} (a : M.Ref N) :
    (pull R a).Qiso := by
  apply (qiso_fiber R M).cancel_left
  rw [fiber_level, CompactSupports.etBC_id]
  exact ((CompactSupports.et S R).id_level_qiso a).comp (qiso_fiber R N)

/-- Agreement with CompactSupports compact supports. -/
def compare (M : X.CModel) (i : ℤ) :
    (C R M).H i ≃+ (CompactSupports.et S R).H X i :=
  ((qiso_fiber R M).equiv i).trans ((CompactSupports.et S R).eval M i).symm

lemma eval_compare (M : X.CModel) (i : ℤ) (x : (C R M).H i) :
    (CompactSupports.et S R).eval M i (compare R M i x) = (fiber R M).H i x :=
  ((CompactSupports.et S R).eval M i).apply_symm_apply _

lemma compare_pull (a : M.Ext N f) {i : ℤ} (x : (C R N).H i) :
    compare R M i ((pull R a).H i x) =
      (CompactSupports.etBC u R).pull f i (compare R N i x) := by
  apply ((CompactSupports.et S R).eval M i).injective
  rw [(CompactSupports.etBC u R).eval_pull a, eval_compare, eval_compare,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, fiber_level,
    Cx.Hom.comp_H]
  rfl

end C

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact
