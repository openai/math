module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-! Lemmas for constant complexes. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {X : Cx} {Y : Cx} {Z : Cx}

namespace CxSh

lemma const_stalk (S : Site) (X : Cx) (p : S.pt) :
    (const S X).stalk p = X := rfl

@[simp]
lemma Arrow.const_base (g : Geom T S) (u : X ⟶ₖ Y) :
    (Arrow.const g u).base = g := rfl

lemma Arrow.const_app (g : Geom T S) (u : X ⟶ₖ Y) (p) :
    (Arrow.const g u).app p = u := rfl

@[simp]
lemma Arrow.const_id (S : Site) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl

lemma Arrow.const_comp (g : Geom T S) (h : Geom R T)
    (u : X ⟶ₖ Y) (v : Y ⟶ₖ Z) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl

lemma Arrow.isPull_const_id (g : Geom T S) (X : Cx) :
    (Arrow.const g (.id X)).IsPull := fun _ _ => Function.bijective_id

def Hom.const (S : Site) (u : X ⟶ₖ Y) :
    (CxSh.const S X).Hom (CxSh.const S Y) :=
  ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩

lemma Hom.const_app (S : Site) (u : X ⟶ₖ Y) (p) :
    (Hom.const S u).app p = u := rfl

lemma Hom.const_arrow (S : Site) (u : X ⟶ₖ Y) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl

@[simp]
lemma Hom.const_id (S : Site) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl

lemma Hom.const_comp (S : Site) (u : X ⟶ₖ Y) (v : Y ⟶ₖ Z) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl

@[simp]
lemma Hom.const_zero (S : Site) :
    Hom.const S (0 : X ⟶ₖ Y) = 0 := rfl

lemma Hom.const_add (S : Site) (u v : X ⟶ₖ Y) :
    Hom.const S (u + v) = Hom.const S u + Hom.const S v := rfl

end CxSh

namespace Cx

lemma Hom.Qiso.const {u : X ⟶ₖ Y} (hu : u.Qiso) (S : Site) :
    (CxSh.Hom.const S u).Qiso := fun _ => hu

lemma ShortExact.const {u : X ⟶ₖ Y} {v : Y ⟶ₖ Z} (h : ShortExact u v) (S : Site) :
    CxSh.ShortExact (.const S u) (.const S v) := fun _ => h

lemma IsGE.const {b : ℤ} (h : X.IsGE b) (S : Site) :
    (CxSh.const S X).IsGE b := fun _ => h

lemma BoundedBelow.const (h : X.BoundedBelow) (S : Site) :
    (CxSh.const S X).BoundedBelow := h.imp fun _ h => h.const S

end Cx

namespace CxSh

/-- Counit for the constant/global adjunction. For a unit see
`coeffSection` in Geo.Betti.Zigzag. -/
noncomputable def constCounit (A : CxSh S) : (const S A.globalCx).Hom A where
  app p := A.sectionEval _ p ()
  map _ := Sheets.map_from_const fun x => x.isGlobal

lemma constCounit_naturality {A : CxSh S} {B : CxSh T} (u : A.Arrow B) :
    B.constCounit.arrow.comp (Arrow.const u.base u.global) =
      u.comp A.constCounit.arrow := by
  refine Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun p => ?_)
  rfl

end CxSh
end OAI.NumberTheory.Transcendence
