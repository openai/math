module

public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushDiagram
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Leray comparison in diagrams

The cochain map `Sites.Map.leray`; its compatibility with
adjunction and the idempotence of the Godement resolution after
applying functors inverting quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Cx (NatX)

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Hom.rg CxSh.Arrow.rg
  CxSh.Arrow.god CxSh.Arrow.push

universe u

variable {J : Type*} [Category* J]

namespace Sites.Map
variable {S : Sites J} {T : Sites J}
variable (f : S.Map T) (A : Coeffs S)

/-- Comparison for derived sections and direct image. -/
def leray : NatX A.Rsections (f.Rpush A).Rsections where
  app i := (f.app i.unop).leray (A.obj i.unop)
  naturality {i _} e :=
    (congrArg (fun a => (CxSh.Arrow.rg a).comp ((f.app i.unop).leray (A.obj i.unop)))
      (f.Rpush_map A e.unop)).trans ((A.map e.unop).leray (f.naturality _))

lemma leray_app (i) : (f.leray A).app i = (f.app i.unop).leray (A.obj i.unop) := rfl

lemma linear_leray {K : Type*} [Ring K] [A.Scalar K] : (f.leray A).Linear K :=
  fun i => (f.app i.unop).linear_leray (A.obj i.unop)

lemma leray_qiso (h : ∀ i, (A.obj i).BoundedBelow) : (f.leray A).Qiso :=
  fun i => (f.app i.unop).leray_qiso (h _)

lemma Rcounit_rg_qiso (h : ∀ i, (A.obj i).BoundedBelow) : (f.Rcounit A).rg.Qiso :=
  fun i => (f.app i.unop).Rcounit_rg_qiso (h _)

end Sites.Map

namespace Coeffs

lemma Arrow.leray {S : Sites J} {T : Sites J} {S' : Sites J} {T' : Sites J}
    {f : S.Map T} {g : S'.Map T'} {i : T'.Map T}
    {A : Coeffs S} {B : Coeffs S'}
    (u : A.Arrow B) (h : i.comp g = f.comp u.base) :
    (u.Rpush f g i h).rg.comp (f.leray A) = (g.leray B).comp u.rg :=
  NatX.ext fun j => by
    rw [NatX.comp_app, Arrow.rg_app, Arrow.Rpush_app]
    exact CxSh.Arrow.leray _ _

lemma Hom.leray {S : Sites J} {T : Sites J} (f : S.Map T)
    {A B : Coeffs S} (u : A.Hom B) :
    (u.Rpush f).rg.comp (f.leray A) = (f.leray B).comp u.rg := by
  rw [← Hom.rg_arrow, Hom.arrow_Rpush, Arrow.leray, Hom.rg_arrow]

end Coeffs

namespace Coeffs

variable {S : Sites J}

section
attribute [local semireducible] CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx CxSh.Arrow.god
def godInto (A : Coeffs S) : NatX A.Rsections A.god.Rsections :=
  A.god.intoRsections

lemma godInto_app (A : Coeffs S) (i) :
    A.godInto.app i = (A.obj i.unop).god.intoRsections := rfl

private lemma coherence (A : Coeffs S) :
    A.god.godInto.comp A.augment.rg =
      A.augment.god.rg.comp A.godInto ∧
    A.god.godInto.comp A.godInto =
      A.god.augment.rg.comp A.godInto := by
  constructor
  · apply NatX.ext
    intro i
    simp only [NatX.comp_app, godInto_app, Hom.rg_app, Hom.god_app]
    exact (A.obj i.unop).augment.god.intoRsections
  · exact NatX.ext fun i => (A.obj i.unop).god.augment.intoRsections

end

lemma godInto_qiso (A : Coeffs S) (h : ∀ i, (A.obj i).BoundedBelow) : A.godInto.Qiso := by
  intro i
  rw [godInto_app]
  exact CxSh.god_intoRsections_qiso _ (h _)

lemma augment_rg_qiso (A : Coeffs S) (h : ∀ i, (A.obj i).BoundedBelow) :
    A.augment.rg.Qiso :=
  fun i => ((A.obj i.unop).augment_qiso (h _)).rg

end Coeffs

namespace Sites.Map

lemma rg_Rcounit_leray {S : Sites J} {T : Sites J} (f : S.Map T) (A : Coeffs S) :
    (f.Rcounit A).rg.comp (f.leray A) = A.godInto :=
  NatX.ext fun i => by
    rw [Coeffs.godInto_app]
    exact (f.app i.unop).rg_Rcounit_leray _

end Sites.Map

section Invert

variable {D : Type*} [Category* D]
  (I : (Jᵒᵖ ⥤ Cx.{u}) ⥤ D)

private abbrev InvertsQiso :=
  ∀ {X Y : Jᵒᵖ ⥤ Cx.{u}} (a : NatX X Y), a.Qiso → IsIso (I.map a.toNatTrans)

private lemma coherent {X Y Z : Jᵒᵖ ⥤ Cx.{u}} {a b : NatX X Y} {c d e : NatX Y Z}
    (hi : InvertsQiso I) (ha : a.Qiso) (he : e.Qiso)
    (h₁ : e.comp a = c.comp b) (h₂ : e.comp b = d.comp b) (h₃ : d.comp a = c.comp a) :
    I.map a.toNatTrans = I.map b.toNatTrans := by
  have transport {f g : NatX X Y} {u v : NatX Y Z} (h : u.comp f = v.comp g) :
      I.map f.toNatTrans ≫ I.map u.toNatTrans = I.map g.toNatTrans ≫ I.map v.toNatTrans := by
    rw [← I.map_comp, ← I.map_comp]
    exact congrArg (fun r => I.map (NatX.toNatTrans r)) h
  have := hi a ha
  have := hi e he
  rw [← cancel_mono (I.map e.toNatTrans), transport h₁, transport h₂,
    (cancel_epi (I.map a.toNatTrans)).mp (transport h₃)]

variable (hi : ∀ {X Y : Jᵒᵖ ⥤ Cx.{u}} (a : NatX X Y), a.Qiso → IsIso (I.map a.toNatTrans))
  {S T : Sites.{u} J}
include hi

lemma Coeffs.augment_rg_any (A : Coeffs.{u,u} S) (h : ∀ i, (A.obj i).BoundedBelow) :
    I.map A.augment.rg.toNatTrans = I.map A.godInto.toNatTrans :=
  coherent I hi (A.augment_rg_qiso h) (A.god.godInto_qiso fun i => (h i).god)
    A.coherence.1 A.coherence.2 (by rw [← Hom.rg_comp, ← Hom.rg_comp, A.augment.augment])

omit hi in
private lemma leray_of {W X Y Z : Jᵒᵖ ⥤ Cx.{u}}
    {a : NatX W X} {b : NatX X Y} {c : NatX W Y}
    {d : NatX Y Z} {e e' : NatX X Z}
    (hd : IsIso (I.map d.toNatTrans))
    (h : d.comp b = e) (g : d.comp c = e'.comp a)
    (he : I.map e'.toNatTrans = I.map e.toNatTrans) :
    I.map (b.comp a).toNatTrans = I.map c.toNatTrans := by
  subst e
  have m {P Q R} (f : NatX P Q) (k : NatX Q R) :
      I.map (k.comp f).toNatTrans = I.map f.toNatTrans ≫ I.map k.toNatTrans :=
    I.map_comp f.toNatTrans k.toNatTrans
  rw [← cancel_mono (I.map d.toNatTrans), ← m, ← m, g, ← NatX.comp_assoc, m, m a e', he]

lemma Sites.Map.leray_Radjoint_any (f : S.Map T)
    {A : Coeffs.{u,u} S} {B : Coeffs.{u,u} T}
    (h : ∀ i, (A.obj i).BoundedBelow) (a : B.Arrow A) (ha : a.base = f) :
    I.map ((f.leray A).comp a.rg).toNatTrans =
      I.map (f.Radjoint a ha).rg.toNatTrans :=
  leray_of I (hi _ (f.Rcounit_rg_qiso A h)) (f.rg_Rcounit_leray A)
    (by rw [← Coeffs.Hom.rg_arrow, ← Coeffs.Arrow.rg_comp, f.Rcounit_Radjoint,
      Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow]) (A.augment_rg_any I hi h)

end Invert

end OAI.NumberTheory.Transcendence
