module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.ValBase
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ValSections

/-!
# Changing base field in the valuation site

Morphisms on good-pair presheaves over a field extension induce geometric
arrows on the associated sheaves. Conversely geometric arrows induce
morphisms on the section presheaves for all schemes.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

attribute [local implicit_reducible] SFT.baseChangeFunctor OAI.NumberTheory.Transcendence.SnPair.baseChangeFunctor OAI.NumberTheory.Transcendence.SnPair.openF OAI.NumberTheory.Transcendence.Deligne.valGeom OAI.NumberTheory.Transcendence.Deligne.ValPt.restrict

namespace OAI.NumberTheory.Transcendence.Deligne

attribute [local instance] Cx.ScalarF.comp'

variable {K L M : Type} [Field K] [Field L] [Field M]
  {σ : K →+* L} {τ : L →+* M}

/-- Maps over a field extension. -/
abbrev SchemeOver (σ : K →+* L) (F : (SchFT K)ᵒᵖ ⥤ Cx) (G : (SchFT L)ᵒᵖ ⥤ Cx) :=
  Cx.NatX F ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ G)

/-- Maps over a field extension on the basis. -/
abbrev BasisOver (σ : K →+* L) (P : (SNC K)ᵒᵖ ⥤ Cx) (Q : (SNC L)ᵒᵖ ⥤ Cx) :=
  Cx.NatX P ((SnPair.baseChangeFunctor (Sp.map σ)).op ⋙ Q)

/-- A geometric arrow over extension of the ground field. -/
structure ValArrow (σ : K →+* L) (A : CxSh (valSite K)) (B : CxSh (valSite L)) where
  app (p : ValPt L) : A.stalk (p.restrict σ) ⟶ₖ B.stalk p
  map (i : ℤ) : ((valGeom σ).pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

variable {A : CxSh (valSite K)} {B : CxSh (valSite L)} {C : CxSh (valSite M)}

@[implicit_reducible] def ValArrow.arrow (f : ValArrow σ A B) : A.Arrow B :=
  ⟨valGeom σ, f.app, f.map⟩

/-! ### Sections -/

abbrev bcPt (σ : K →+* L) (X : SchFT K) (p : ValPt L) :
    (X.baseChange (Sp.map σ)).pt p.s ≃ X.pt (p.restrict σ).s :=
  valCartEquiv (X.cart (Sp.map σ)) p

lemma bcPt_map {X Y : SchFT K} (f : X ⟶ Y) (p : ValPt L) (x) :
    bcPt σ Y p ((f.baseChange (Sp.map σ)).pt x) = f.pt (bcPt σ X p x) :=
  valCart_comm (SFT.comm_baseChange f (Sp.map σ)) p x

lemma bcPt_comp (σ : K →+* L) (τ : L →+* M) (X : SchFT K) (p : ValPt M) (x) :
    bcPt (τ.comp σ) X p
      ((X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.pt x) =
      bcPt σ X (p.restrict τ) (bcPt τ _ p x) := by
  let b := X.cart (Sp.map σ)
  let c := (X.baseChange (Sp.map σ)).cart (Sp.map τ)
  let a := (c.comp b).cast (Sp.map_comp τ σ).symm
  exact (valCart_comm (a.comm_iso _) p x).trans
    ((SFT.pt_id _).trans (valCart_comp b c p x))

def bcPiece (σ : K →+* L) (X : SchFT K) :
    Sh.Piece (valGeom σ) (valRep X) (valRep (X.baseChange (Sp.map σ))) :=
  ⟨fun p => bcPt σ X p, (valCart (X.cart _)).map⟩

def sectionsOver (f : ValArrow σ A B) : SchemeOver σ (sectionsF A) (sectionsF B) where
  app X := f.arrow.onSection (bcPiece σ X.unop)
  naturality g := Cx.Hom.ext fun i s => atPt_ext fun p x =>
    congrArg (fun y => (f.app p).f i ((atPt A _ y).f i s)) (bcPt_map g.unop p x)

lemma atPt_sectionsOver (f : ValArrow σ A B) (X : SchFT K)
    (p : ValPt L) (x : (X.baseChange (Sp.map σ)).pt p.s) (i s) :
    (atPt B p x).f i (((sectionsOver f).app (op X)).f i s) =
      (f.app p).f i ((atPt A (p.restrict σ) (bcPt σ X p x)).f i s) := rfl

lemma sectionsOver_semi {R : Type*} [Ring R] {S : Type*} [Ring S] [A.Scalar R] [B.Scalar S]
    {η : R →+* S} {f : ValArrow σ A B} (h : f.arrow.Semilinear η) :
    (sectionsOver f).Semilinear η :=
  fun X => h.onSection (bcPiece σ X.unop)

private lemma heq_app {S : Site} {T : Site} {D : CxSh S} {E : CxSh T} {u v : D.Arrow E}
    (h : u = v) (p) : HEq (u.app p) (v.app p) := by cases h; rfl

lemma sectionsOver_square {A' : CxSh (valSite K)} {B' : CxSh (valSite L)}
    (a : ValArrow σ A B) (a' : ValArrow σ A' B')
    (f : A.Hom A') (g : B.Hom B')
    (h : g.arrow.comp a.arrow = a'.arrow.comp f.arrow) (X : SchFT K) :
    ((sectionsMap g).app (op (X.baseChange (Sp.map σ)))).comp ((sectionsOver a).app (op X)) =
      ((sectionsOver a').app (op X)).comp ((sectionsMap f).app (op X)) :=
  Cx.Hom.ext fun i s => atPt_ext fun p x =>
    congrArg (fun t : A.stalk _ ⟶ₖ B'.stalk p =>
      t.f i ((atPt A _ (bcPt σ X p x)).f i s)) (eq_of_heq (heq_app h p))

lemma sectionsOver_comp (a : ValArrow σ A B) (b : ValArrow τ B C)
    (c : ValArrow (τ.comp σ) A C)
    (h : b.arrow.comp a.arrow = c.arrow) (X : SchFT K) :
    ((sectionsOver b).app (op (X.baseChange (Sp.map σ)))).comp ((sectionsOver a).app (op X)) =
      ((sectionsF C).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((sectionsOver c).app (op X)) := by
  ext i s
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  refine atPt_ext fun p x => ?_
  rw [atPt_map, atPt_sectionsOver, atPt_sectionsOver, atPt_sectionsOver, bcPt_comp]
  exact congrArg (fun t : A.stalk _ ⟶ₖ C.stalk p => t.f i _)
    (eq_of_heq (heq_app h p))

/-- The identification for base change along Sp of the identity. -/
abbrev ringIdIso (X : SchFT K) :
    X.baseChange (Sp.map (RingHom.id K)) ≅ X :=
  (X.cart _).iso ((SFT.Cart.id X).cast Sp.map_id.symm)

abbrev ringIdBasisIso (W : SNC K) :
    W.baseChange (Sp.map (RingHom.id K)) ≅ W :=
  (W.cart _).iso ((SnPair.Cart.id W).cast Sp.map_id.symm)

lemma bcPt_id (X : SchFT K) (p : ValPt K) (x) :
    bcPt (RingHom.id K) X p x = (ringIdIso X).hom.pt x := by
  have h := valCart_comm ((X.cart _).comm_iso ((SFT.Cart.id X).cast Sp.map_id.symm)) p x
  rw [valCart_id, SFT.pt_id] at h
  exact h.symm

lemma sectionsOver_id (a : ValArrow (RingHom.id K) A A)
    (h : a.arrow = .id A) (X : SchFT K) :
    (sectionsOver a).app (op X) = (sectionsF A).map (ringIdIso X).hom.op := by
  ext i s
  refine atPt_ext fun p x => ?_
  rw [atPt_sectionsOver,atPt_map,bcPt_id]
  have e : a.app p = .id _ := eq_of_heq (heq_app h p)
  rw [e]
  rfl

/-- Test equality of sections, also after changing the base. -/
lemma pairs_ext_bc {X : SchFT K} {i : ℤ}
    {s t : ((sectionsF B).obj (op (X.baseChange (Sp.map σ)))).E i}
    (h : ∀ (W : SNC K) (f : W.U ⟶ X),
      ((sectionsF B).map (f.baseChange (Sp.map σ)).op).f i s =
        ((sectionsF B).map (f.baseChange (Sp.map σ)).op).f i t) : s = t := by
  refine atPt_ext fun p x => ?_
  obtain ⟨W,z,f,hx⟩ := (p.restrict σ).refines.exists_lift X (bcPt σ X p x)
  obtain ⟨z,rfl⟩ := (bcPt σ W.U p).surjective z
  obtain rfl : (f.baseChange (Sp.map σ)).pt z = x :=
    (bcPt σ X p).injective ((bcPt_map f p z).trans hx)
  rw [← atPt_map, ← atPt_map, h]

/-! ### Association -/

variable {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SNC L)ᵒᵖ ⥤ Cx} {N : (SNC M)ᵒᵖ ⥤ Cx}

lemma bcPt_symm_map {X Y : SchFT K} (f : X ⟶ Y) (p : ValPt L) (x) :
    (bcPt σ Y p).symm (f.pt x) = (f.baseChange (Sp.map σ)).pt ((bcPt σ X p).symm x) := by
  apply (bcPt σ Y p).injective
  rw [bcPt_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The induced geometric arrow, characterized by its effect on germs. -/
@[no_expose] def assocOver (a : BasisOver σ P Q) :
    ValArrow σ (associated P) (associated Q) where
  app p := (valSite K).germCxLift P
    (fun W x =>
      (germAt Q (W.baseChange (Sp.map σ)) p ((bcPt σ W.U p).symm x)).comp (a.app (op W)))
    (by
      intro W W' g y i s
      simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
      rw [← a.naturality_apply]
      change (germAt Q (W'.baseChange (Sp.map σ)) p _).f i
        ((Q.map (g.baseChange (Sp.map σ)).op).f i _) =
        (germAt Q (W.baseChange (Sp.map σ)) p ((bcPt σ W.U p).symm (g.U.pt y))).f i _
      rw [bcPt_symm_map,germAt_map]; rfl)
  map i := (valSite K).pull_assocCx_map P (valGeom σ) i (fun W s =>
    ((associated Q).map_sectionEval (U := valRep (W.U.baseChange (Sp.map σ)))
      (((germSections Q).app (op (W.baseChange (Sp.map σ)))).f i ((a.app (op W)).f i s))).comp
      (valOver_inv (W.U.cart (Sp.map σ))))

lemma assocOver_germ (a : BasisOver σ P Q) (W : SNC K) (p : ValPt L) (x) (i s) :
    ((assocOver a).app p).f i ((germAt P W (p.restrict σ) x).f i s) =
      (germAt Q (W.baseChange (Sp.map σ)) p ((bcPt σ W.U p).symm x)).f i
        ((a.app (op W)).f i s) := by rfl

lemma assocOver_bcPt (a : BasisOver σ P Q) (W : SNC K) (p : ValPt L) (x) (i s) :
    ((assocOver a).app p).f i ((germAt P W (p.restrict σ) (bcPt σ W.U p x)).f i s) =
      (germAt Q (W.baseChange (Sp.map σ)) p x).f i ((a.app (op W)).f i s) := by
  rw [assocOver_germ,Equiv.symm_apply_apply]

lemma assocOver_semi {R : Type*} [Ring R] {S : Type*} [Ring S]
    [Cx.ScalarF R P] [Cx.ScalarF S Q]
    {η : R →+* S} {a : BasisOver σ P Q} (h : a.Semilinear η) :
    (assocOver a).arrow.Semilinear η := by
  intro p i r
  change ∀ s, ((assocOver a).app p).f i (r • s) = η r • ((assocOver a).app p).f i s
  intro s
  obtain ⟨W,x,t,rfl⟩ := germAt_surj P _ s
  rw [← germAt_linear,assocOver_germ,assocOver_germ,h,germAt_linear]

abbrev assocMap {P' : (SNC K)ᵒᵖ ⥤ Cx} (f : Cx.NatX P P') :
    (associated P).Hom (associated P') :=
  (valSite K).assocMap P f

lemma assocMap_germ {P' : (SNC K)ᵒᵖ ⥤ Cx} (f : Cx.NatX P P') (W : SNC K)
    (p : ValPt K) (x) (i s) :
    ((assocMap f).app p).f i ((germAt P W p x).f i s) =
      (germAt P' W p x).f i ((f.app (op W)).f i s) := rfl

lemma assocOver_square {P' : (SNC K)ᵒᵖ ⥤ Cx} {Q' : (SNC L)ᵒᵖ ⥤ Cx}
    (a : BasisOver σ P Q) (a' : BasisOver σ P' Q')
    (f : Cx.NatX P P') (g : Cx.NatX Q Q')
    (h : ∀ W : SNC K,
      (g.app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) =
        (a'.app (op W)).comp (f.app (op W))) :
    (assocMap g).arrow.comp (assocOver a).arrow =
      (assocOver a').arrow.comp (assocMap f).arrow := by
  refine CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    fun p => heq_of_eq ?_
  change ((assocMap g).app p).comp ((assocOver a).app p) =
    ((assocOver a').app p).comp ((assocMap f).app (p.restrict σ))
  ext i s
  obtain ⟨W,x,t,rfl⟩ := germAt_surj P _ s
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [assocOver_germ, assocMap_germ, assocMap_germ, assocOver_germ]
  exact congrArg _ (congrArg (fun u => Cx.Hom.f u i t) (h W))

lemma assocOver_comp (a : BasisOver σ P Q) (b : BasisOver τ Q N)
    (c : BasisOver (τ.comp σ) P N)
    (h : ∀ W : SNC K,
      (b.app (op (W.baseChange (Sp.map σ)))).comp (a.app (op W)) =
        (N.map (W.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
          (c.app (op W))) :
    (assocOver b).arrow.comp (assocOver a).arrow = (assocOver c).arrow := by
  refine CxSh.Arrow.ext (valGeom_comp σ τ).symm fun p => heq_of_eq ?_
  change ((assocOver b).app p).comp ((assocOver a).app (p.restrict τ)) =
    (assocOver c).app p
  ext i s
  obtain ⟨W,x,t,rfl⟩ := germAt_surj P _ s
  obtain ⟨y,rfl⟩ := (bcPt σ W.U (p.restrict τ)).surjective x
  obtain ⟨z,rfl⟩ := (bcPt τ _ p).surjective y
  rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,assocOver_bcPt]
  let W' := W.baseChange (Sp.map σ)
  refine (assocOver_bcPt b W' p z i _).trans ?_
  conv_rhs => rw [← bcPt_comp]
  let g := (W.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom
  refine Eq.trans ?_ (assocOver_bcPt c W p (g.U.pt z) i t).symm
  refine Eq.trans ?_ (germAt_map N g p z _)
  exact congrArg _ (congrArg (fun u => Cx.Hom.f u i t) (h W))

lemma assocOver_id (a : BasisOver (RingHom.id K) P P)
    (h : ∀ W : SNC K, a.app (op W) = P.map (ringIdBasisIso W).hom.op) :
    (assocOver a).arrow = .id _ := by
  refine CxSh.Arrow.ext valGeom_id.symm fun p => heq_of_eq ?_
  change (assocOver a).app p = .id _
  ext i s
  obtain ⟨W,x,t,rfl⟩ := germAt_surj P _ s
  obtain ⟨z,rfl⟩ := (bcPt _ W.U p).surjective x
  rw [assocOver_bcPt,bcPt_id,h]
  exact germAt_map P (ringIdBasisIso W).hom p z t

end OAI.NumberTheory.Transcendence.Deligne
