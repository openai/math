module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-!
# Base change and cohomology comparison

`Geom.BaseChange` is the condition that derived base change is a quasi-isomorphism,
for a given square and coefficient complex. `Geom.Compare` is that pull on
cohomology gives an isomorphism.

Here definitions and formalities (later further results using exactness properties
of Godement functors).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}


namespace Geom

/-- The BC arrow for a commuting square. -/
noncomputable abbrev bcArrow (h : i.comp g = f.comp j) (A : CxSh X) :
    (f.Rpush A).Arrow (g.Rpush (j.pullCx A)) :=
  (j.pullCxArrow A).Rpush _ _ _ h

def BaseChange (h : i.comp g = f.comp j) (A : CxSh X) : Prop :=
  (bcArrow h A).Qiso

def Compare (j : Geom X' X) (A : CxSh X) : Prop :=
  (j.pullCxArrow A).rg.Qiso

end Geom

namespace CxSh

namespace Hom

variable {A : CxSh X} {B : CxSh X}

lemma rg_bijective (u : A.Hom B) (h : ∀ p i, Function.Bijective ((u.app p).f i)) (k) :
    Function.Bijective (u.rg.f k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨(u.binv h).rg.f k, ?_, ?_⟩
  · intro x
    change ((u.binv h).rg.comp u.rg).f k x = _
    rw [← rg_comp, binv_comp, rg_id]; rfl
  · intro x
    change (u.rg.comp (u.binv h).rg).f k x = _
    rw [← rg_comp, comp_binv, rg_id]; rfl


lemma Rpush_bijective (u : A.Hom B) (h : ∀ p i, Function.Bijective ((u.app p).f i)) (f : Geom X Y) (p k) :
    Function.Bijective (((u.Rpush f).app p).f k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨(((u.binv h).Rpush f).app p).f k, ?_, ?_⟩
  · intro x
    change ((((u.binv h).Rpush f).comp (u.Rpush f)).app p).f k x = _
    rw [← Rpush_comp, binv_comp, Rpush_id]; rfl
  · intro x
    change (((u.Rpush f).comp ((u.binv h).Rpush f)).app p).f k x = _
    rw [← Rpush_comp, comp_binv, Rpush_id]; rfl

end Hom

namespace Arrow
variable {A : CxSh X} {B : CxSh X'} {u : A.Arrow B}

lemma hom_comp_pullCxArrow (u : A.Arrow B) :
    u.hom.arrow.comp (u.base.pullCxArrow A) = u := by
  refine ext (Geom.comp_id _) (fun p => ?_)
  rfl

lemma Rpush_post {C : CxSh X'} (v : B.Hom C) (u : A.Arrow B)
    (h : i.comp g = f.comp u.base) :
    (v.Rpush g).arrow.comp (u.Rpush _ _ _ h) = (v.arrow.comp u).Rpush _ _ _
      (show i.comp g = f.comp (u.base.comp (.id _)) by rw [Geom.comp_id, h]) := by
  rw [Hom.arrow_Rpush, Rpush_comp]
  exact Rpush_congr rfl (i.comp_id) _ _


lemma Rpush_pre {C : CxSh X} (u : A.Arrow B) (v : C.Hom A)
    (h : i.comp g = f.comp u.base) :
    (u.Rpush _ _ _ h).comp (v.Rpush f).arrow = (u.comp v.arrow).Rpush _ _ _
      (show i.comp g = f.comp ((Geom.id _).comp u.base) by rw [Geom.id_comp, h]) := by
  rw [Hom.arrow_Rpush, Rpush_comp]
  exact Rpush_congr rfl (i.id_comp) _ _

lemma Rpush_hom (u : A.Arrow B) (h : i.comp g = f.comp u.base) :
    (u.hom.Rpush g).arrow.comp (Geom.bcArrow h A) = u.Rpush _ _ _ h := by
  rw [Geom.bcArrow, Rpush_post]
  exact Rpush_congr (hom_comp_pullCxArrow u) rfl _ _

end Arrow
end CxSh

namespace Geom

variable {A : CxSh X} {B : CxSh X'}

lemma bcArrow_naturality (h : i.comp g = f.comp j) {C : CxSh X} (v : A.Hom C) :
    ((j.pullCxHom v).Rpush g).arrow.comp (bcArrow h A) =
      (bcArrow h C).comp (v.Rpush f).arrow := by
  unfold bcArrow
  rw [CxSh.Arrow.Rpush_post, CxSh.Arrow.Rpush_pre]
  exact CxSh.Arrow.Rpush_congr (pullCxArrow_square j v) rfl _ _


namespace BaseChange

lemma iff_qiso_aux (h : i.comp g = f.comp j) (u : A.Arrow B) (e : u.base = j)
    (hu : (u.hom.Rpush g).Qiso) :
    BaseChange h A ↔ (u.Rpush f g i (by rw [e]; exact h)).Qiso := by
  subst j
  rw [← CxSh.Arrow.Rpush_hom]
  exact ⟨fun H => hu.arrow.comp H, hu.cancel_arrow⟩

lemma iff_arrow (h : i.comp g = f.comp j) (u : A.Arrow B)
    (e : u.base = j) (hu : u.IsPull) :
    BaseChange h A ↔ (u.Rpush f g i (by rw [e]; exact h)).Qiso :=
  iff_qiso_aux h u e (fun p => Cx.Hom.qiso_of_bijective _ (u.hom.Rpush_bijective hu g p))

lemma arrow {h : i.comp g = f.comp j} (H : BaseChange h A)
    (u : A.Arrow B) (e : u.base = j) (hu : u.IsPull) :
    (u.Rpush f g i (by rw [e]; exact h)).Qiso :=
  (iff_arrow h u e hu).mp H

end BaseChange

lemma compare_naturality (j : Geom X' X) {C : CxSh X} (v : A.Hom C) :
    (j.pullCxHom v).rg.comp (j.pullCxArrow A).rg =
      (j.pullCxArrow C).rg.comp v.rg := by
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp,
      pullCxArrow_square, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]


namespace Compare

lemma iff_qiso_aux (u : A.Arrow B) (e : u.base = j) (hu : u.hom.rg.Qiso) :
    Compare j A ↔ u.rg.Qiso := by
  subst j
  conv => rhs; rw [← u.hom_comp_pullCxArrow, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]
  exact ⟨hu.comp, hu.cancel_left⟩

lemma iff_arrow (u : A.Arrow B) (e : u.base = j) (hu : u.IsPull) :
    Compare j A ↔ u.rg.Qiso :=
  iff_qiso_aux u e (Cx.Hom.qiso_of_bijective _ (u.hom.rg_bijective hu))

lemma arrow (H : Compare j A) (u : A.Arrow B) (e : u.base = j) (hu : u.IsPull) :
    u.rg.Qiso :=
  (iff_arrow u e hu).mp H

lemma id : Compare (.id _) A := by
  rw [iff_arrow (j := .id X) (.id A) rfl CxSh.Arrow.isPull_id, CxSh.Arrow.rg_id]
  exact Cx.Hom.qiso_id

variable {k : Geom Y X'}

lemma comp_iff (j : Geom X' X) (k : Geom Y X') (A : CxSh X) :
    (j.comp k).Compare A ↔
      ((k.pullCxArrow _).rg.comp (j.pullCxArrow A).rg).Qiso := by
  rw [← CxSh.Arrow.rg_comp]
  exact iff_arrow _ rfl ((k.isPull_pullCxArrow _).comp (j.isPull_pullCxArrow _))

lemma comp (hj : j.Compare A) (hk : k.Compare (j.pullCx A)) :
    (j.comp k).Compare A :=
  (comp_iff ..).mpr (Cx.Hom.Qiso.comp hk hj)


lemma cancel_left (hj : j.Compare A) (H : (j.comp k).Compare A) :
    k.Compare (j.pullCx A) :=
  Cx.Hom.Qiso.cancel_right hj ((comp_iff ..).mp H)

lemma cancel_right (hk : k.Compare (j.pullCx A)) (H : (j.comp k).Compare A) :
    j.Compare A :=
  Cx.Hom.Qiso.cancel_left hk ((comp_iff ..).mp H)

end Compare

namespace BaseChange

lemma id (f : Geom X Y) :
    BaseChange ((id_comp f).trans (comp_id f).symm) A := by
  rw [iff_arrow _ (.id A) (show _ = Geom.id _ from rfl) CxSh.Arrow.isPull_id, CxSh.Arrow.Rpush_id]
  exact CxSh.Arrow.qiso_id

variable {X'' : Site} {Y'' : Site} {f'' : Geom X'' Y''} {k : Geom X'' X'} {l : Geom Y'' Y'}
variable {h : i.comp g = f.comp j} {h' : l.comp f'' = g.comp k}

lemma paste_horiz (h : i.comp g = f.comp j) (h' : l.comp f'' = g.comp k) :
    (i.comp l).comp f'' = f.comp (j.comp k) := by
  rw [comp_assoc, h', ← comp_assoc, h, comp_assoc]

lemma horiz_iff (h : i.comp g = f.comp j) (h' : l.comp f'' = g.comp k) :
    BaseChange (paste_horiz h h') A ↔ ((bcArrow h' _).comp (bcArrow h A)).Qiso := by
  unfold bcArrow
  rw [CxSh.Arrow.Rpush_comp]
  exact iff_arrow (paste_horiz h h') ((k.pullCxArrow _).comp (j.pullCxArrow A)) rfl
    ((k.isPull_pullCxArrow _).comp (j.isPull_pullCxArrow _))


lemma horiz (H : BaseChange h A) (H' : BaseChange h' (j.pullCx A)) :
    BaseChange (paste_horiz h h') A :=
  (horiz_iff ..).mpr (CxSh.Arrow.Qiso.comp H' H)

lemma of_horiz (H : BaseChange h A) (HH : BaseChange (paste_horiz h h') A) :
    BaseChange h' (j.pullCx A) :=
  CxSh.Arrow.Qiso.cancel_right H ((horiz_iff h h').mp HH)

lemma at_horiz (H' : BaseChange h' (j.pullCx A))
    (HH : BaseChange (paste_horiz h h') A) (p : Y''.pt) :
    ((bcArrow h A).app (l p)).Qiso :=
  (H' p).cancel_left ((horiz_iff h h').mp HH p)

end BaseChange
end Geom
end OAI.NumberTheory.Transcendence
