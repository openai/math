module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# More on the derived adjoint map

Naturality and compatibility with composition. Criterion for
an arrow to induce a quasi-isomorphism on derived sections. In
particular the ordinary counit does so if ordinary to derived
push is a quasi-isomorphism.
-/

public section

namespace OAI.NumberTheory.Transcendence.Geom

open CxSh

attribute [local irreducible] CxSh.Hom.god CxSh.Arrow.god CxSh.Hom.rg CxSh.Arrow.rg

variable {S : Site} {T : Site} {S' : Site} {T' : Site}
variable (f : Geom S T)

lemma intoRpush_ext {A : CxSh S} {B : CxSh T'}
    {u v : B.Arrow (f.Rpush A)} (h : u.base = v.base)
    (e : (f.Rcounit A).comp u = (f.Rcounit A).comp v) : u = v :=
  f.intoPush_ext h e

variable {A : CxSh S} {B : CxSh T}

/-- Compatibility of derived adjoint with a square of arrows. -/
lemma Radjoint_naturality (g : Geom S' T') {A' : CxSh S'} {B' : CxSh T'}
    (u : B.Arrow A) (v : B'.Arrow A') (a : A.Arrow A') (b : B.Arrow B')
    (e : a.comp u = v.comp b) (hu : u.base = f) (hv : v.base = g)
    (i : Geom T' T) (hb : b.base = i) (w : i.comp g = f.comp a.base) :
    (a.Rpush f g i w).comp (f.Radjoint u hu).arrow = (g.Radjoint v hv).arrow.comp b := by
  refine g.intoRpush_ext ?_ ?_
  · change (Geom.id T).comp i = b.base.comp (Geom.id T')
    rw [id_comp, comp_id, hb]
  rw [← Arrow.comp_assoc, Arrow.Rcounit_Rpush, Arrow.comp_assoc, Rcounit_Radjoint,
    ← Arrow.comp_assoc, ← Arrow.augment, Arrow.comp_assoc, e]
  symm
  rw [← Arrow.comp_assoc, Rcounit_Radjoint, Arrow.comp_assoc]

section
variable (g : Geom T T') {C : CxSh T'}
variable (u : B.Arrow A) (v : C.Arrow B)
variable (hu : u.base = f) (hv : v.base = g)
variable (h : (u.comp v).base = g.comp f)

include hv in
lemma mid_Radjoint :
    (f.mid g A.god).comp ((g.comp f).Radjoint (u.comp v) h).arrow =
      (f.Radjoint u hu).arrow.comp v := by
  refine f.intoRpush_ext ?_ ?_
  · change (Geom.id T').comp g = v.base.comp (Geom.id T)
    rw [id_comp, comp_id, hv]
  rw [← Arrow.comp_assoc]
  change ((f.counitCx A.god).comp _).comp _ = _
  rw [counit_mid]
  change ((g.comp f).Rcounit A).comp _ = _
  rw [Rcounit_Radjoint]
  symm
  rw [← Arrow.comp_assoc, Rcounit_Radjoint, Arrow.comp_assoc]

lemma Radjoint_comp :
    (f.composeR g A).comp ((g.comp f).Radjoint (u.comp v) h) =
      ((f.Radjoint u hu).Rpush g).comp (g.Radjoint v hv) := by
  refine Hom.arrow_injective (g.intoRpush_ext rfl ?_)
  rw [Hom.comp_arrow, ← Arrow.comp_assoc, Rcounit_composeR,
    Arrow.comp_assoc, f.mid_Radjoint g u v hu hv h]
  symm
  rw [Hom.comp_arrow, ← Arrow.comp_assoc, Hom.Rcounit_Rpush,
    Arrow.comp_assoc, Rcounit_Radjoint,
    ← Arrow.comp_assoc, ← Hom.comp_arrow, ← Hom.augment, Hom.comp_arrow, Arrow.comp_assoc]

end

lemma qiso_rg_Radjoint_iff (u : B.Arrow A) (hu : u.base = f) (hA : A.BoundedBelow) :
    (f.Radjoint u hu).rg.Qiso ↔ u.rg.Qiso := by
  have e (i) : ((f.leray A).comp u.rg).H i = (f.Radjoint u hu).rg.H i := by
    rw [Cx.Hom.comp_H]
    exact AddMonoidHom.ext (f.leray_Radjoint_H hA u hu i)
  rw [show (f.Radjoint u hu).rg.Qiso ↔ ((f.leray A).comp u.rg).Qiso from by
    simp only [Cx.Hom.Qiso, e]]
  exact ⟨(f.leray_qiso hA).cancel_left, (f.leray_qiso hA).comp⟩

lemma Radjoint_counit (A : CxSh S) :
    f.Radjoint (f.counitCx A) rfl = f.pushToR A :=
  Hom.arrow_injective <| f.intoRpush_ext rfl <| by
    rw [Rcounit_Radjoint, Rcounit_pushToR]

lemma counit_rg_qiso_of_pushToR (hA : A.BoundedBelow) (h : (f.pushToR A).Qiso) :
    (f.counitCx A).rg.Qiso := by
  rw [← f.qiso_rg_Radjoint_iff (f.counitCx A) rfl hA, Radjoint_counit]
  exact h.rg

end OAI.NumberTheory.Transcendence.Geom
