module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.ValArrow
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement

/-!
# Extension from good pairs

The additive functor `extend` on cochain presheaves on `SNC K` (good pairs),
evaluated on *all* finite-type separated schemes over the field K, and its
unit map. This is valuation sheafification followed by Godement sections.
We record here the strict cochain functoriality, including over field extensions.
This module does not assume characteristic zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SnPair.openF

variable {K L M : Type} [Field K] [Field L] [Field M]
  {R : Type*} [Ring R] {S : Type*} [Ring S] {η : R →+* S}


def extend (P : (SNC K)ᵒᵖ ⥤ Cx) : (SchFT K)ᵒᵖ ⥤ Cx :=
  sectionsF (associated P).god

instance (P : (SNC K)ᵒᵖ ⥤ Cx) [Cx.ScalarF R P] : Cx.ScalarF R (extend P) :=
  inferInstanceAs (Cx.ScalarF R (sectionsF (associated P).god))

variable {P : (SNC K)ᵒᵖ ⥤ Cx} {P' : (SNC K)ᵒᵖ ⥤ Cx}

def extendMap (a : Cx.NatX P P') : Cx.NatX (extend P) (extend P') :=
  sectionsMap (assocMap a).god

lemma extendMap_id (P : (SNC K)ᵒᵖ ⥤ Cx) :
    extendMap (.id P) = .id _ := by
  unfold extendMap assocMap
  rw [Site.assocMap_id,CxSh.Hom.god_id]
  exact sectionsMap_id

lemma extendMap_comp {P'' : (SNC K)ᵒᵖ ⥤ Cx}
    (b : Cx.NatX P' P'') (a : Cx.NatX P P') :
    extendMap (b.comp a) = (extendMap b).comp (extendMap a) := by
  unfold extendMap assocMap
  rw [Site.assocMap_comp,CxSh.Hom.god_comp]
  exact sectionsMap_comp _ _

lemma assocMap_add (a b : Cx.NatX P P') :
    assocMap (a + b) = assocMap a + assocMap b := by
  ext p i s
  obtain ⟨W,x,t,rfl⟩ := germAt_surj P _ s
  exact map_add ((germAt P' W p x).f i) ((a.app (op W)).f i t) ((b.app (op W)).f i t)

lemma extendMap_add (a b : Cx.NatX P P') :
    extendMap (a+b) = extendMap a + extendMap b := by
  unfold extendMap
  rw [assocMap_add,CxSh.Hom.god_add]
  exact sectionsMap_add ..

lemma extendMap_zero :
    extendMap (0 : Cx.NatX P P') = 0 :=
  by simpa using extendMap_add (0 : Cx.NatX P P') 0

lemma extendMap_semilinear [Cx.ScalarF R P] [Cx.ScalarF S P']
    {a : Cx.NatX P P'} (h : a.Semilinear η) :
    (extendMap a).Semilinear η :=
  sectionsMap_semilinear ((valSite K).assocMap_semilinear P h).god

lemma extendMap_linear [Cx.ScalarF R P] [Cx.ScalarF R P']
    {a : Cx.NatX P P'} (h : a.Linear R) : (extendMap a).Linear R :=
  extendMap_semilinear (η := RingHom.id R) h

section
variable {I : Type*} [Category* I] {J : Type*} [Category* J]
variable (E : (I ⥤ Cx) → J ⥤ Cx)
    (emap : ∀ {A B}, Cx.NatX A B → Cx.NatX (E A) (E B))
    (hid : ∀ A, emap (.id A) = .id _)
    (hcomp : ∀ {A B C} (g : Cx.NatX B C) (f : Cx.NatX A B),
      emap (g.comp f) = (emap g).comp (emap f))
include hid hcomp
def natXFunctor : (I ⥤ Cx) ⥤ (J ⥤ Cx) where
  obj := E
  map f := (emap (.ofNatTrans f)).toNatTrans
  map_id A := congrArg Cx.NatX.toNatTrans (hid A)
  map_comp f g := congrArg Cx.NatX.toNatTrans (hcomp (.ofNatTrans g) (.ofNatTrans f))

lemma natXFunctor_map {A B} (f : Cx.NatX A B) :
    (natXFunctor E emap hid hcomp).map f.toNatTrans = (emap f).toNatTrans := rfl

lemma natXFunctor_additive (hadd : ∀ {A B} (f g : Cx.NatX A B), emap (f+g) = emap f + emap g) :
    (natXFunctor E emap hid hcomp).Additive where
  map_add {_ _ f g} := congrArg Cx.NatX.toNatTrans (hadd (.ofNatTrans f) (.ofNatTrans g))

end

def extendFunctor (K : Type) [Field K] :
    ((SNC K)ᵒᵖ ⥤ Cx) ⥤ ((SchFT K)ᵒᵖ ⥤ Cx) :=
  natXFunctor extend extendMap extendMap_id extendMap_comp

instance : (extendFunctor K).Additive :=
  natXFunctor_additive _ _ _ _ extendMap_add

lemma extendFunctor_map {P P' : (SNC K)ᵒᵖ ⥤ Cx} (a : Cx.NatX P P') :
    (extendFunctor K).map a.toNatTrans = (extendMap a).toNatTrans :=
  natXFunctor_map extend extendMap extendMap_id extendMap_comp a

/-! ### The unit -/

abbrev restrictBasis (F : (SchFT K)ᵒᵖ ⥤ Cx) :=
  (SnPair.openF _).op ⋙ F

variable {F : (SchFT K)ᵒᵖ ⥤ Cx} {F' : (SchFT K)ᵒᵖ ⥤ Cx}

abbrev restrictMap (f : Cx.NatX F F') : Cx.NatX (restrictBasis F) (restrictBasis F') :=
  f.whisker _

def unit (P : (SNC K)ᵒᵖ ⥤ Cx) :
    Cx.NatX P (restrictBasis (extend P)) :=
  (restrictMap (sectionsMap (associated P).augment)).comp (germSections P)

lemma unit_linear (P : (SNC K)ᵒᵖ ⥤ Cx) [Cx.ScalarF R P] :
    (unit P).Linear R :=
  fun W => ((associated P).intoCochains_linear (valRep W.unop.U)).comp (germSections_linear P W)

lemma germSections_naturality (a : Cx.NatX P P') :
    (restrictMap (sectionsMap (assocMap a))).comp (germSections P) =
      (germSections P').comp a := rfl

lemma unit_naturality (a : Cx.NatX P P') :
    (restrictMap (extendMap a)).comp (unit P) = (unit P').comp a := by
  unfold unit extendMap extend
  rw [Cx.NatX.comp_assoc, ← germSections_naturality]
  have e := congrArg (fun f => restrictMap (sectionsMap f)) (assocMap a).augment
  exact congrArg (fun α => Cx.NatX.comp α (germSections P)) e.symm

lemma extend_ext {X : SchFT K} {i : ℤ} {s t : ((extend P).obj (op X)).E i}
    (h : ∀ (W : SNC K) (f : W.U ⟶ X),
      ((extend P).map f.op).f i s = ((extend P).map f.op).f i t) : s = t :=
  pairs_ext h

lemma into_extend_ext {a b : Cx.NatX F (extend P)}
    (h : ∀ W : SNC K, a.app (op W.U) = b.app (op W.U)) : a = b :=
  sections_ext h

def fullUnit (F : (SchFT K)ᵒᵖ ⥤ Cx) : Cx.NatX F (extend (restrictBasis F)) :=
  kan (unit (restrictBasis F))

lemma fullUnit_app (F : (SchFT K)ᵒᵖ ⥤ Cx) (W : SNC K) :
    (fullUnit F).app (op W.U) = (unit (restrictBasis F)).app (op W) :=
  kan_app _ W


lemma restrict_fullUnit (F : (SchFT K)ᵒᵖ ⥤ Cx) :
    restrictMap (fullUnit F) = unit (restrictBasis F) :=
  Cx.NatX.ext fun W => fullUnit_app F W.unop

lemma fullUnit_linear (F : (SchFT K)ᵒᵖ ⥤ Cx) [Cx.ScalarF R F] :
    (fullUnit F).Linear R :=
  sections_semi (σ := RingHom.id R) (by
    intro W
    rw [fullUnit_app]
    exact unit_linear (R := R) (restrictBasis F) (op W))

lemma fullUnit_naturality (f : Cx.NatX F F') :
    (extendMap (restrictMap f)).comp (fullUnit F) = (fullUnit F').comp f := by
  refine into_extend_ext fun W => ?_
  rw [Cx.NatX.comp_app,Cx.NatX.comp_app,fullUnit_app,fullUnit_app]
  exact congrArg (fun α => Cx.NatX.app α (op W)) (unit_naturality (restrictMap f))

/-! ### Base change -/

attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor

variable {σ : K →+* L} {τ : L →+* M}
  {Q : (SNC L)ᵒᵖ ⥤ Cx} {Q' : (SNC L)ᵒᵖ ⥤ Cx} {N : (SNC M)ᵒᵖ ⥤ Cx}
  {G : (SchFT L)ᵒᵖ ⥤ Cx}

def ValArrow.god {A : CxSh (valSite K)} {B : CxSh (valSite L)}
    (u : ValArrow σ A B) : ValArrow σ A.god B.god :=
  ⟨u.arrow.god.app, u.arrow.god.map⟩

lemma ValArrow.arrow_god {A : CxSh (valSite K)} {B : CxSh (valSite L)}
    (u : ValArrow σ A B) : u.god.arrow = u.arrow.god := rfl

def extendOver (σ : K →+* L) (a : BasisOver σ P Q) :
    SchemeOver σ (extend P) (extend Q) :=
  sectionsOver (assocOver a).god

lemma extendOver_semilinear [Cx.ScalarF R P] [Cx.ScalarF S Q]
    {a : BasisOver σ P Q} (h : a.Semilinear η) :
    (extendOver σ a).Semilinear η := by
  refine sectionsOver_semi ?_
  rw [ValArrow.arrow_god]
  exact (assocOver_semi h).god

lemma extendOver_id (a : BasisOver (RingHom.id K) P P)
    (h : ∀ W : SNC K, a.app (op W) = P.map (ringIdBasisIso W).hom.op) (X : SchFT K) :
    (extendOver _ a).app (op X) = (extend P).map (ringIdIso X).hom.op := by
  refine sectionsOver_id (assocOver a).god ?_ X
  rw [ValArrow.arrow_god,assocOver_id a h,CxSh.Arrow.god_id]

lemma extendOver_comp (a : BasisOver σ P Q) (b : BasisOver τ Q N)
    (c : BasisOver (τ.comp σ) P N)
    (h : ∀ W : SNC K,
      (b.app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) =
        (N.map (W.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
          (c.app (op W)))
    (X : SchFT K) :
    ((extendOver _ b).app (op (X.baseChange (Sp.map σ)))).comp ((extendOver _ a).app (op X)) =
      ((extend N).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((extendOver _ c).app (op X)) := by
  refine sectionsOver_comp (assocOver a).god (assocOver b).god (assocOver c).god ?_ X
  rw [ValArrow.arrow_god,ValArrow.arrow_god,ValArrow.arrow_god,
    ← CxSh.Arrow.god_comp,assocOver_comp a b c h]

lemma extendOver_square
    (a : BasisOver σ P Q) (a' : BasisOver σ P' Q')
    (f : Cx.NatX P P') (g : Cx.NatX Q Q')
    (h : ∀ W : SNC K,
      (g.app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) =
        (a'.app (op W)).comp (f.app (op W))) (X : SchFT K) :
    ((extendMap g).app (op (X.baseChange (Sp.map σ)))).comp ((extendOver _ a).app (op X)) =
      ((extendOver _ a').app (op X)).comp ((extendMap f).app (op X)) := by
  refine sectionsOver_square (assocOver a).god (assocOver a').god
    (assocMap f).god (assocMap g).god ?_ X
  rw [ValArrow.arrow_god, ValArrow.arrow_god, CxSh.Hom.arrow_god, CxSh.Hom.arrow_god,
    ← CxSh.Arrow.god_comp, ← CxSh.Arrow.god_comp, assocOver_square a a' f g h]

lemma germOver_naturality (a : BasisOver σ P Q) (W : SNC K) :
    ((sectionsOver (assocOver a)).app (op W.U)).comp ((germSections P).app (op W)) =
      ((germSections Q).app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) :=
  Cx.Hom.ext fun i s => atPt_ext fun p x => assocOver_bcPt a W p x i s


lemma extendOver_unit (a : BasisOver σ P Q) (W : SNC K) :
    ((extendOver _ a).app (op W.U)).comp ((unit P).app (op W)) =
      ((unit Q).app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) := by
  have h := sectionsOver_square (assocOver a) (assocOver a).god
    (associated P).augment (associated Q).augment (assocOver a).arrow.augment W.U
  have h₁ := congrArg (fun v => Cx.Hom.comp v ((germSections P).app (op W))) h
  have h₂ := congrArg (((sectionsMap (associated Q).augment).app _).comp) (germOver_naturality a W)
  exact h₁.symm.trans h₂

lemma into_extendOver_ext {a b : SchemeOver σ F (extend Q)}
    (h : ∀ W : SNC K, a.app (op W.U) = b.app (op W.U)) : a = b := by
  ext ⟨X⟩ i s
  refine pairs_ext_bc fun W f => ?_
  exact (a.naturality_apply f.op s).trans
    ((congrArg (fun v => Cx.Hom.f v i _) (h W)).trans (b.naturality_apply f.op s).symm)

abbrev restrictOver (f : SchemeOver σ F G) :
    BasisOver σ (restrictBasis F) (restrictBasis G) :=
  f.whisker (SnPair.openF _).op

lemma extendOver_fullUnit (f : SchemeOver σ F G) :
    (extendOver _ (restrictOver f)).comp (fullUnit F) =
      ((fullUnit G).whisker _).comp f := by
  refine into_extendOver_ext fun W => ?_
  change ((extendOver _ (restrictOver f)).app _).comp ((fullUnit F).app (op W.U)) =
    ((fullUnit G).app (op (W.baseChange (Sp.map σ)).U)).comp (f.app (op W.U))
  rw [fullUnit_app,fullUnit_app]
  exact extendOver_unit (restrictOver f) W

end OAI.NumberTheory.Transcendence.Deligne
