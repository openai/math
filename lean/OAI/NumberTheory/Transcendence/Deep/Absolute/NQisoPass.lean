module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.NQiso
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cart
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Passage lemmas after inverting a natural number

Through sheaf cohomology (assuming continuity), and cell cohomology.
-/

public section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

open Cx

universe u v w

variable {p : ℕ}

section
variable {S : Site.{u}} {A B : CxSh.{u,w} S}
open CxSh

lemma CohCompactSite.nAcyclic (h : CohCompactSite.{u,v,w} S) (bd : A.BoundedBelow)
    (hA : ∀ q, (A.stalk q).NAcyclic p) :
    A.Rsections.NAcyclic p :=
  h.torsion bd p hA

lemma CohCompactSite.nQiso (h : CohCompactSite.{u,v,w} S)
    (a : A.BoundedBelow) (b : B.BoundedBelow)
    {f : A.Hom B} (hf : ∀ q, (f.app q).NQiso p) :
    f.rg.NQiso p := by
  have ft : (CxSh.fiber f).Rsections.NAcyclic p :=
    h.nAcyclic (a.fiber b) fun q => Cx.fiber.nAcyclic_iff.mpr (hf q)
  have bt : (CxSh.fiber (.id B)).Rsections.NAcyclic p :=
    h.nAcyclic (b.fiber b) fun q => Cx.fiber.nAcyclic_iff.mpr Hom.qiso_id.nQiso
  exact (CxSh.fiber.isCart_onCochains_toPath f _).nQiso_iff.mp (Hom.nQiso_of_null ft bt)

end

namespace Cell

variable {C : Type*} [Category* C] (X : Cell C) {P : Cᵒᵖ ⥤ Cx}

lemma nAcyclic (h : ∀ i, (P.obj (op (X.X i))).NAcyclic p) : (X.coh P).NAcyclic p := by
  intro n
  let : ScalarF ℤ P := ScalarF.int _
  refine X.devissage_H ℤ (fun M _ _ => NNull p M) (fun _ => .of_subsingleton) ?_ (fun i => h i _)
  intro _ _ _ _ _ _ _ _ _ f g e
  exact NNull.extension (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) e

lemma nQiso_cohNat {Q : Cᵒᵖ ⥤ Cx} {f : NatX P Q}
    (h : ∀ i, (f.app (op (X.X i))).NQiso p) : (X.cohNat f).NQiso p :=
  fiber.nAcyclic_iff.mp ((iso_qiso (X.cohFiberIso f)).nQiso.nAcyclic_iff.mp
    (X.nAcyclic fun i => fiber.nAcyclic_iff.mpr (h i)))

lemma nQiso_cohAlong {D : Type*} [Category* D] (F : C ⥤ D) {Q : Dᵒᵖ ⥤ Cx}
    {f : NatX P (F.op ⋙ Q)} (h : ∀ i, (f.app (op (X.X i))).NQiso p) :
    (X.cohAlong F f).NQiso p := by
  rw [cohAlong_eq]
  exact (iso_qiso (X.cohMapIso F Q).symm).nQiso.comp (X.nQiso_cohNat h)

end Cell
end OAI.NumberTheory.Transcendence
