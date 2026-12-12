module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Defs
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Hcell

/-!
# Cell cohomology with tray coefficients

Convenience API of `TrayCoeffs.Map.hcell`. For vertical maps it is
important to remember that this is via the associated *arrow*,
thus to connect with vertical RG API use `Map.hcell_cxHom`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {I J : Type*} [Category* I] [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}
variable {W W' : Cell J} {i : ℤ}

namespace TrayCoeffs

variable {A : TrayCoeffs S} {B : TrayCoeffs T} {C : TrayCoeffs U} {D : TrayCoeffs V}
variable {f : T.Map S} {g : U.Map T}

abbrev hcell (A : TrayCoeffs S) (W : Cell J) (i : ℤ) := A.cdga.hcell W i

namespace Arrow

abbrev hcell (u : A.Arrow B) (W : Cell J) (i : ℤ) :
    A.hcell W i →+ B.hcell W i :=
  u.cdga.hcell W i

lemma hcell_id (A : TrayCoeffs S) (W : Cell J) (i : ℤ) :
    (id A).hcell W i = AddMonoidHom.id _ :=
  CDGACoeffs.Arrow.hcell_id A.cdga W i

lemma hcell_comp (v : B.Arrow C) (u : A.Arrow B) (W : Cell J) (i : ℤ) :
    (v.comp u).hcell W i = (v.hcell W i).comp (u.hcell W i) :=
  CDGACoeffs.Arrow.hcell_comp v.cdga u.cdga W i

lemma hcell_comp_apply (v : B.Arrow C) (u : A.Arrow B) (x : A.hcell W i) :
    (v.comp u).hcell W i x = v.hcell W i (u.hcell W i x) := by
  rw [hcell_comp]; rfl

lemma hcell_square {u : A.Arrow B} {v : B.Arrow C} {s : A.Arrow D} {t : D.Arrow C}
    (h : v.comp u = t.comp s) (x : A.hcell W i) :
    v.hcell W i (u.hcell W i x) = t.hcell W i (s.hcell W i x) := by
  rw [← hcell_comp_apply, h, hcell_comp_apply]

end Arrow
namespace Map

abbrev hcell (u : Map f A B) (W : Cell J) (i : ℤ) :
    A.hcell W i →+ B.hcell W i :=
  u.cdga.hcell W i

lemma arrow_hcell (u : Map f A B) (W : Cell J) (i : ℤ) :
    u.arrow.hcell W i = u.hcell W i := rfl

lemma hcell_congr {u : Map f A B} {f' : T.Map S} {v : Map f' A B} (h : u.arrow = v.arrow)
    (W : Cell J) (i : ℤ) :
    u.hcell W i = v.hcell W i :=
  congrArg (fun t => t.hcell W i) h

lemma hcell_id (A : TrayCoeffs S) (W : Cell J) (i : ℤ) :
    (id A).hcell W i = AddMonoidHom.id _ :=
  Arrow.hcell_id A W i

lemma hcell_comp (v : Map g B C) (u : Map f A B) (W : Cell J) (i : ℤ) :
    (v.comp u).hcell W i = (v.hcell W i).comp (u.hcell W i) :=
  Arrow.hcell_comp v.arrow u.arrow W i

lemma hcell_comp_apply (v : Map g B C) (u : Map f A B) (x : A.hcell W i) :
    (v.comp u).hcell W i x = v.hcell W i (u.hcell W i x) := by
  rw [hcell_comp]; rfl

lemma hcell_square {u : Map f A B} {v : Map g B C}
    {f' : V.Map S} {g' : U.Map V} {s : Map f' A D} {t : Map g' D C}
    (h : (v.comp u).arrow = (t.comp s).arrow) (x : A.hcell W i) :
    v.hcell W i (u.hcell W i x) = t.hcell W i (s.hcell W i x) := by
  rw [← hcell_comp_apply, hcell_congr h, hcell_comp_apply]

variable {A' : TrayCoeffs S} {B' : TrayCoeffs T}

lemma hcell_pre (u : Map f A B) (s : A'.Hom A) (x : A'.hcell W i) :
    (u.pre s).hcell W i x = u.hcell W i (s.hcell W i x) := by
  rw [← arrow_hcell, pre_arrow, Arrow.hcell_comp_apply]; rfl

lemma hcell_post (u : Map f A B) (t : B.Hom B') (x : A.hcell W i) :
    (u.post t).hcell W i x = t.hcell W i (u.hcell W i x) := by
  rw [← arrow_hcell, post_arrow, Arrow.hcell_comp_apply]; rfl

lemma hcell_pre_post {u : Map f A B} {t : B.Hom B'}
    {s : A.Hom A'} {v : Map f A' B'} (h : u.post t = v.pre s)
    (x : A.hcell W i) :
    t.hcell W i (u.hcell W i x) = v.hcell W i (s.hcell W i x) := by
  rw [← hcell_post, h, hcell_pre]

end Map

abbrev hpull (A : TrayCoeffs S) (g : W ⟶ W') (i : ℤ) :
    A.hcell W' i →+ A.hcell W i :=
  A.cdga.cx.hpull g i

abbrev hpre (A : TrayCoeffs S) (F : I ⥤ J) (X : Cell I) (i : ℤ) :
    A.hcell (X.map F) i ≃+ (A.reindex F).hcell X i :=
  A.cdga.cx.hpre F X i

lemma Map.hcell_cxHom {A' : TrayCoeffs S} (u : A.Hom A') (W : Cell J) (i : ℤ) :
    u.hcell W i = u.cdga.cxHom.hcell W i :=
  u.cdga.hcell_cxHom W i

lemma Map.hpull_hcell (u : Map f A B) (g : W ⟶ W') (x : A.hcell W' i) :
    B.hpull g i (u.hcell W' i x) = u.hcell W i (A.hpull g i x) :=
  u.cdga.cx.hcell_naturality g i x

lemma Map.hpre_hcell (u : Map f A B) (F : I ⥤ J) (X : Cell I)
    (x : A.hcell (X.map F) i) :
    B.hpre F X i (u.hcell _ i x) = (u.reindex F).hcell X i (A.hpre F X i x) :=
  u.cdga.cx.hcell_pre F X i x

end TrayCoeffs
end OAI.NumberTheory.Transcendence
