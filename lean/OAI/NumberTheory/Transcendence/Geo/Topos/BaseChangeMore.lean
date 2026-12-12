module

public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-! # Formal properties of pull, cohomology comparison, and base change -/

public section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

namespace CxSh

variable {A : CxSh X} {B : CxSh X} {C : CxSh X}

lemma IsGE.pullCx {b : ℤ} (h : A.IsGE b) (j : Geom X' X) : (j.pullCx A).IsGE b :=
  fun p => h (j p)

lemma BoundedBelow.pullCx (h : A.BoundedBelow) (j : Geom X' X) :
    (j.pullCx A).BoundedBelow := h.imp (fun _ h => h.pullCx j)

lemma ShortExact.pullCx {u : A.Hom B} {v : B.Hom C} (h : ShortExact u v) (j : Geom X' X) :
    ShortExact (j.pullCxHom u) (j.pullCxHom v) :=
  fun p => h (j p)

lemma Hom.Qiso.pullCxHom {u : A.Hom B} (h : u.Qiso) (j : Geom X' X) :
    (j.pullCxHom u).Qiso := fun p => h (j p)

lemma Hom.QisoLE.pullCxHom {u : A.Hom B} {b} (h : u.QisoLE b) (j : Geom X' X) :
    (j.pullCxHom u).QisoLE b := fun p => h (j p)

lemma Arrow.IsPull.qiso {D : CxSh X'} {u : A.Arrow D} (h : u.IsPull) : u.Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (h p)

lemma Arrow.qiso_iff_across {A' : CxSh X'} {B' : CxSh X'}
    {t : A.Arrow A'} {b : B.Arrow B'} {u : A.Hom B} {v : A'.Hom B'}
    (sq : v.arrow.comp t = b.comp u.arrow)
    (hu : u.Qiso) (hv : v.Qiso) : t.Qiso ↔ b.Qiso :=
  ⟨fun ht => hu.arrow.cancel_right (sq ▸ hv.arrow.comp ht),
   fun hb => hv.cancel_arrow (sq.symm ▸ hb.comp hu.arrow)⟩

end CxSh

lemma Cx.Hom.qiso_iff_across {A : Cx} {A' : Cx} {B : Cx} {B' : Cx}
    {t : A ⟶ₖ A'} {b : B ⟶ₖ B'} {u : A ⟶ₖ B} {v : A' ⟶ₖ B'}
    (sq : v.comp t = b.comp u) (hu : u.Qiso) (hv : v.Qiso) : t.Qiso ↔ b.Qiso :=
  ⟨fun ht => hu.cancel_right (sq ▸ hv.comp ht),
   fun hb => hv.cancel_left (sq.symm ▸ hb.comp hu)⟩


namespace Geom

variable {A : CxSh X} {B : CxSh X} {A' : CxSh X'}

section
variable (j : Geom X' X) {C : CxSh X}

@[simp]
lemma pullCxHom_id : j.pullCxHom (.id A) = .id _ := rfl

lemma pullCxHom_comp (v : B.Hom C) (u : A.Hom B) :
    j.pullCxHom (v.comp u) = (j.pullCxHom v).comp (j.pullCxHom u) := rfl

@[simp]
lemma pullCxHom_zero : j.pullCxHom (0 : A.Hom B) = 0 := rfl

lemma pullCxHom_add (u v : A.Hom B) :
    j.pullCxHom (u+v) = j.pullCxHom u + j.pullCxHom v := rfl

lemma qiso_pullCxArrow (A : CxSh X) : (j.pullCxArrow A).Qiso :=
  (j.isPull_pullCxArrow A).qiso
end

namespace Compare

lemma iff_qiso (u : A.Arrow A') (e : u.base = j) (hu : u.Qiso) :
    Compare j A ↔ u.rg.Qiso :=
  iff_qiso_aux u e (show u.hom.Qiso from hu).rg

lemma qiso (H : Compare j A) (u : A.Arrow A') (e : u.base = j) (hu : u.Qiso) :
    u.rg.Qiso := (iff_qiso u e hu).mp H

lemma of_qiso (j : Geom X' X) (u : A.Hom B) (hu : u.Qiso) :
    Compare j A ↔ Compare j B :=
  Cx.Hom.qiso_iff_across (compare_naturality j u) hu.rg (hu.pullCxHom j).rg

end Compare

namespace BaseChange

lemma iff_qiso (h : i.comp g = f.comp j) (u : A.Arrow A') (e : u.base = j) (hu : u.Qiso) :
    BaseChange h A ↔ (u.Rpush f g i (by rw [e]; exact h)).Qiso :=
  iff_qiso_aux h u e ((show u.hom.Qiso from hu).Rpush g)

lemma qiso {h : i.comp g = f.comp j} (H : BaseChange h A)
    (u : A.Arrow A') (e : u.base = j) (hu : u.Qiso) :
    (u.Rpush f g i (by rw [e]; exact h)).Qiso :=
  (iff_qiso h u e hu).mp H

lemma of_qiso (h : i.comp g = f.comp j) (u : A.Hom B) (hu : u.Qiso) :
    BaseChange h A ↔ BaseChange h B :=
  CxSh.Arrow.qiso_iff_across (bcArrow_naturality h u) (hu.Rpush f)
    ((hu.pullCxHom j).Rpush g)

variable {h : i.comp g = f.comp j}

lemma compare_iff (H : BaseChange h A) (hA : A.BoundedBelow) :
    j.Compare A ↔ i.Compare (f.Rpush A) := by
  rw [Compare.iff_qiso (j := i) (bcArrow h A) rfl H]
  exact Cx.Hom.qiso_iff_across ((j.pullCxArrow A).leray h).symm
    (f.leray_qiso hA) (g.leray_qiso (hA.pullCx j))

variable {Z : Site} {Z' : Site} {l : Geom Z' Z} {a : Geom Y Z} {b : Geom Y' Z'}
  {k : l.comp b = a.comp i}

lemma paste_vert (h : i.comp g = f.comp j) (k : l.comp b = a.comp i) :
    l.comp (b.comp g) = (a.comp f).comp j := by
  rw [← comp_assoc, k, comp_assoc, h, comp_assoc]

lemma vert_iff (H : BaseChange h A) (k : l.comp b = a.comp i) (hA : A.BoundedBelow) :
    BaseChange (paste_vert h k) A ↔ BaseChange k (f.Rpush A) := by
  rw [iff_qiso k (bcArrow h A) rfl H]
  exact CxSh.Arrow.qiso_iff_across ((j.pullCxArrow A).composeR h k)
    (f.composeR_qiso a hA) (g.composeR_qiso b (hA.pullCx j))

lemma vert (H : BaseChange h A) (K : BaseChange k (f.Rpush A)) (hA : A.BoundedBelow) :
    BaseChange (paste_vert h k) A :=
  (H.vert_iff k hA).mpr K

end BaseChange
end Geom
end OAI.NumberTheory.Transcendence
