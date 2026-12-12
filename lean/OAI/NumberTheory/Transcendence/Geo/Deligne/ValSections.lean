module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Site
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Sections on the valuation site

Any sheaf (complex) is evaluated on all finite-type schemes, compatibly with
the original site. This computes right Kan extension along the interior functor:
a map into these section complexes extends uniquely.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {K : Type} [Field K]
  {R : Type*} [Ring R] {S : Type*} [Ring S]

def sectionsF (A : CxSh (valSite K)) : (SchFT K)ᵒᵖ ⥤ Cx where
  obj X := A.sectionCx (valRep X.unop)
  map f := A.res (valRepMap f.unop)
  map_id X := by rw [unop_id,valRepMap_id]; rfl
  map_comp f g := by rw [unop_comp,valRepMap_comp]; rfl

def atPt (A : CxSh (valSite K)) {X : SchFT K} (p : ValPt K) (x : X.pt p.s) :
    (sectionsF A).obj (op X) ⟶ₖ A.stalk p :=
  A.sectionEval _ p x

variable {A : CxSh (valSite K)} {B : CxSh (valSite K)}
  {X Y : SchFT K} {i : ℤ}

lemma atPt_map (p : ValPt K) (x : X.pt p.s) (f : X ⟶ Y) (s) :
    (atPt A p x).f i (((sectionsF A).map f.op).f i s) =
      (atPt A p (f.pt x)).f i s := rfl


lemma atPt_ext {s t : ((sectionsF A).obj (op X)).E i}
    (h : ∀ (p : ValPt K) (x : X.pt p.s),
      (atPt A p x).f i s = (atPt A p x).f i t) : s = t :=
  CxSh.section_ext h

/-- Test equality on good pairs. -/
lemma pairs_ext {s t : ((sectionsF A).obj (op X)).E i}
    (h : ∀ (W : SNC K) (f : W.U ⟶ X),
      ((sectionsF A).map f.op).f i s = ((sectionsF A).map f.op).f i t) : s = t := by
  refine atPt_ext fun p x => ?_
  obtain ⟨W,z,f,rfl⟩ := p.refines.exists_lift X x
  rw [← atPt_map, ← atPt_map, h]

instance [A.Scalar R] : Cx.ScalarF R (sectionsF A) where
  scalar X := (inferInstance : (A.sectionCx (valRep X.unop)).Scalar R)
  linear f := A.res_linear (valRepMap f.unop)

lemma atPt_linear [A.Scalar R] (p : ValPt K) (x : X.pt p.s) :
    (atPt A p x).Linear R := fun _ _ _ => rfl

def sectionsMap (f : A.Hom B) : Cx.NatX (sectionsF A) (sectionsF B) where
  app X := f.onSection (valRep X.unop)
  naturality _ := rfl

lemma atPt_sectionsMap (f : A.Hom B) (p : ValPt K) (x : X.pt p.s) (s) :
    (atPt B p x).f i (((sectionsMap f).app (op X)).f i s) =
    (f.app p).f i ((atPt A p x).f i s) := rfl

lemma sectionsMap_semilinear [A.Scalar R] [B.Scalar S]
    {σ : R →+* S} {f : A.Hom B} (h : f.Semilinear σ) :
    (sectionsMap f).Semilinear σ :=
  fun X => h.onSection (valRep X.unop)

lemma sectionsMap_id :
    sectionsMap (.id A) = .id (sectionsF A) := rfl

lemma sectionsMap_comp {C : CxSh (valSite K)} (g : B.Hom C) (f : A.Hom B) :
    sectionsMap (g.comp f) = (sectionsMap g).comp (sectionsMap f) := rfl

lemma sectionsMap_add (f g : A.Hom B) :
    sectionsMap (f+g) = sectionsMap f + sectionsMap g := rfl

/-! ### Extending from the basis -/

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp'

variable {P : (SchFT K)ᵒᵖ ⥤ Cx}

lemma sections_ext {α β : Cx.NatX P (sectionsF A)}
    (h : ∀ W : SNC K, α.app (op W.U) = β.app (op W.U)) : α = β := by
  ext ⟨X⟩ i s
  refine pairs_ext fun W f => ?_
  rw [α.naturality_apply, β.naturality_apply, h]

lemma sections_semi [Cx.ScalarF R P] [A.Scalar S] {σ : R →+* S}
    {α : Cx.NatX P (sectionsF A)}
    (h : ∀ W : SNC K, (α.app (op W.U)).Semilinear σ) :
    α.Semilinear σ := by
  rintro ⟨X⟩ i r s
  refine pairs_ext fun W f => ?_
  rw [α.naturality_apply, Cx.linear_map (sectionsF A), α.naturality_apply,
      Cx.linear_map P, h]

variable (a : Cx.NatX ((SnPair.openF _).op ⋙ P)
                       ((SnPair.openF _).op ⋙ sectionsF A))

private lemma exists_level (X : SchFT K) :
    ∃ m : P.obj (op X) ⟶ₖ (sectionsF A).obj (op X),
      ∀ (W : SNC K) (f : W.U ⟶ X) i s,
        ((sectionsF A).map f.op).f i (m.f i s) =
          (a.app (op W)).f i ((P.map f.op).f i s) := by
  have interp (p : ValPt K) := interpolate (p := p) (X := X)
    (fun W f z => (atPt A p z).comp ((a.app (op W)).comp (P.map f.op)))
    (by
      intro W W' g f z
      ext i s
      simp only [op_comp, P.map_comp, Cx.Hom.comp_f, Cx.comp_f, AddMonoidHom.comp_apply]
      rw [← atPt_map]
      exact congrArg ((atPt A p z).f i) (a.naturality_apply g.op _).symm)
  choose k hk using interp
  refine ⟨A.toSection (valRep X) k ?_, ?_⟩
  · refine fun i s => valSheets_map fun W f => ?_
    have hg : (valSheets W.U).Good (U := W) (fun _ z => z) :=
      (valSheets_good (𝟙 W.U)).congr fun _ _ => SFT.pt_id _
    refine (A.map_sectionEval (U := valRep W.U)
      ((a.app (op W)).f i ((P.map f.op).f i s)) hg).congr fun p z => ?_
    rw [hk]; rfl
  · intro W f i s
    refine atPt_ext fun p z => ?_
    change (k p (f.pt z)).f i s = _
    rw [hk]; rfl

private lemma exists_kan :
    ∃ α : Cx.NatX P (sectionsF A), ∀ W : SNC K, α.app (op W.U) = a.app (op W) := by
  choose m hm using exists_level a
  refine ⟨⟨fun X => m X.unop, ?_⟩, ?_⟩
  · intro X Y f
    ext i s
    simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
    refine pairs_ext fun W g => ?_
    have h := hm _ W (g ≫ f.unop) i s
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp, Functor.map_comp] at h
    rw [hm]
    exact h
  · intro W
    ext i s
    have h := hm _ W (𝟙 _) i s
    rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    exact h

/-- Extend a map into section complexes. -/
@[no_expose] def kan : Cx.NatX P (sectionsF A) := (exists_kan a).choose

lemma kan_app (W : SNC K) : (kan a).app (op W.U) = a.app (op W) :=
  (exists_kan a).choose_spec W

variable (Q : (SNC K)ᵒᵖ ⥤ Cx)

abbrev associated : CxSh (valSite K) := (valSite K).assocCx Q

def germAt (W : SNC K) (p : ValPt K) (x : W.U.pt p.s) :
    Q.obj (op W) ⟶ₖ (associated Q).stalk p :=
  (valSite K).cxGerm Q (U := W) (p := p) x

lemma germAt_map {W W' : SNC K} (f : W' ⟶ W) (p : ValPt K) (x : W'.U.pt p.s) (s) :
    (germAt Q W' p x).f i ((Q.map f.op).f i s) = (germAt Q W p (f.U.pt x)).f i s :=
  (valSite K).cxGerm_map Q f (p := p) x i s

lemma germAt_surj (p : ValPt K) (s : ((associated Q).stalk p).E i) :
    ∃ (W : SNC K) (x : W.U.pt p.s), ∃ t, (germAt Q W p x).f i t = s :=
  (valSite K).cxGerm_surj Q i s

lemma germAt_linear [Cx.ScalarF R Q] (W : SNC K) (p : ValPt K) (x : W.U.pt p.s) :
    (germAt Q W p x).Linear R :=
  (valSite K).cxGerm_linear Q (U := W) (p := p) x

def germSections :
    Cx.NatX Q ((SnPair.openF _).op ⋙ sectionsF (associated Q)) where
  app W := (associated Q).toSection (valRep W.unop.U) (germAt Q W.unop)
    (by
      intro i s
      change (valSheets W.unop.U).Map _ _
      rw [valSheets_open]
      exact ((valSite K).cxGerm_good Q i s).map)
  naturality f := Cx.Hom.ext fun i s => atPt_ext fun p x => (germAt_map Q f.unop p x s).symm

lemma atPt_germ (W : SNC K) (p : ValPt K) (x : W.U.pt p.s) (s) :
    (atPt (associated Q) p x).f i (((germSections Q).app (op W)).f i s) =
      (germAt Q W p x).f i s := rfl

lemma germSections_linear [Cx.ScalarF R Q] : (germSections Q).Linear R :=
  fun W i r s => atPt_ext fun p x => germAt_linear Q W.unop p x i r s

end OAI.NumberTheory.Transcendence.Deligne
