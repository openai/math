module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Cart
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Cartesian squares under derived direct image

Also a vertical variant `Arrow.RpushOver` of derived direct image for
arrows on different sites over a common site, and a reduction of
cartesian squares on global cohomology assuming Leray comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site}

namespace IsCart

variable {T : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
variable {t : A.Hom B} {l : A.Hom C} {r : B.Hom D} {b : C.Hom D}

lemma push_section_iff (w : r.comp t = b.comp l) (f : Geom S T) (U : Sh T) :
    Cx.IsCart ((t.push f).onSection U) ((l.push f).onSection U)
      ((r.push f).onSection U) ((b.push f).onSection U) ↔
    Cx.IsCart (t.onSection (f.pullSh U)) (l.onSection (f.pullSh U))
      (r.onSection (f.pullSh U)) (b.onSection (f.pullSh U)) :=
  Cx.isCart_iff_of_cube _ _ _ _
    (t.pushSection_natural f U) (l.pushSection_natural f U)
    (r.pushSection_natural f U) (b.pushSection_natural f U)
    (by rw [← Hom.comp_onSection, ← Hom.comp_onSection, ← Hom.push_comp,
          ← Hom.push_comp, w])
    (fiber.sq_section w _)
    (f.pushSection_qiso _ _) (f.pushSection_qiso _ _)
    (f.pushSection_qiso _ _) (f.pushSection_qiso _ _)

lemma Rpush_onSection (s : IsCart t l r b) (f : Geom S T) (U : Sh T) :
    Cx.IsCart ((t.Rpush f).onSection U) ((l.Rpush f).onSection U)
      ((r.Rpush f).onSection U) ((b.Rpush f).onSection U) :=
  (push_section_iff s.god.comm f U).mpr (s.onCochains _)

lemma Rpush (s : IsCart t l r b) (f : Geom S T) :
    IsCart (t.Rpush f) (l.Rpush f) (r.Rpush f) (b.Rpush f) :=
  of_chart (by rw [← Hom.Rpush_comp, ← Hom.Rpush_comp, s.comm])
    fun _ => s.Rpush_onSection f _

end IsCart

namespace Arrow

variable {X : Site} {Z : Site} {Y : Site} {W : Site}
  {A : CxSh X} {B : CxSh Z} {C : CxSh Y} {D : CxSh W}
  {a : Geom X S} {g : Geom Z S} {c : Geom Y S} {d : Geom W S}

/-- Vertical version over a common base. -/
def RpushOver (t : A.Arrow B) (w : g = a.comp t.base) :
    (a.Rpush A).Hom (g.Rpush B) :=
  (t.Rpush a g (.id _) ((Geom.id_comp g).trans w)).vertical rfl

lemma RpushOver_arrow (t : A.Arrow B) (w : g = a.comp t.base) :
    (t.RpushOver w).arrow = t.Rpush a g (.id _) ((Geom.id_comp g).trans w) :=
  arrow_vertical ..

lemma RpushOver_leray (t : A.Arrow B) (wt : g = a.comp t.base) :
    (t.RpushOver wt).rg.comp (a.leray A) = (g.leray B).comp t.rg := by
  rw [← Hom.rg_arrow, RpushOver_arrow, leray]

lemma RpushOver_comp (r : B.Arrow D) (t : A.Arrow B)
    (wr : d = g.comp r.base) (wt : g = a.comp t.base) :
    (r.RpushOver wr).comp (t.RpushOver wt) =
      (r.comp t).RpushOver (by rw [wr, wt, Geom.comp_assoc]; rfl) := by
  apply Hom.arrow_injective
  rw [Hom.comp_arrow, RpushOver_arrow, RpushOver_arrow, RpushOver_arrow, Rpush_comp]
  exact Rpush_congr rfl (Geom.id_comp _) _ _

lemma RpushOver_hom {T : CxSh X} (t : A.Hom T) (a : Geom X S) :
    t.arrow.RpushOver (show a = a.comp t.arrow.base from (Geom.comp_id a).symm) =
      t.Rpush a := by
  apply Hom.arrow_injective
  rw [RpushOver_arrow, Hom.arrow_Rpush]

lemma RpushOver_congr {t t' : A.Arrow B} (e : t = t')
    (wt : g = a.comp t.base) (wt' : g = a.comp t'.base) :
    t.RpushOver wt = t'.RpushOver wt' := by subst t'; rfl

variable {t : A.Arrow B} {l : A.Arrow C} {r : B.Arrow D} {b : C.Arrow D}
  (w : r.comp t = b.comp l)
  (wt : g = a.comp t.base) (wl : c = a.comp l.base)
  (wr : d = g.comp r.base) (wb : d = c.comp b.base)

include w

lemma RpushOver_square :
    (r.RpushOver wr).comp (t.RpushOver wt) = (b.RpushOver wb).comp (l.RpushOver wl) := by
  rw [RpushOver_comp, RpushOver_comp]
  exact RpushOver_congr w _ _

/-- Reduction of global-cohomology squares via Leray. -/
lemma isCart_rg_of_leray
    (ha : (a.leray A).Qiso) (hg : (g.leray B).Qiso)
    (hc : (c.leray C).Qiso) (hd : (d.leray D).Qiso)
    (s : IsCart (t.RpushOver wt) (l.RpushOver wl) (r.RpushOver wr) (b.RpushOver wb)) :
    Cx.IsCart t.rg l.rg r.rg b.rg :=
  (Cx.isCart_iff_of_cube _ _ _ _
    (t.RpushOver_leray wt).symm (l.RpushOver_leray wl).symm
    (r.RpushOver_leray wr).symm (b.RpushOver_leray wb).symm
    (by rw [← rg_comp, ← rg_comp, w]) s.rg.comm ha hg hc hd).mpr s.rg

omit w in
lemma qiso_rg_of_leray
    (ha : (a.leray A).Qiso) (hg : (g.leray B).Qiso)
    (h : (t.RpushOver wt).Qiso) : t.rg.Qiso :=
  (Cx.qiso_iff_square (t.RpushOver_leray wt) ha hg).mpr h.rg

end Arrow

end OAI.NumberTheory.Transcendence.CxSh
