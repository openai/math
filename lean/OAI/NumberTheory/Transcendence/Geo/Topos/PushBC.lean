module

public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk

/-! # Base change (termwise)

Parallel to (and some proofs adapted from) `BaseChange`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

namespace Geom

abbrev pushBcArrow (h : i.comp g = f.comp j) (A : CxSh X) :
    (f.pushCx A).Arrow (g.pushCx (j.pullCx A)) :=
  (j.pullCxArrow A).push _ _ _ h

def PushBaseChange (h : i.comp g = f.comp j) (A : CxSh X) : Prop :=
  (pushBcArrow h A).IsPull

end Geom

namespace CxSh

lemma Hom.push_bijective {A : CxSh X} {B : CxSh X} (u : A.Hom B)
    (h : ∀ p i, Bijective ((u.app p).f i)) (f : Geom X Y) (p k) :
    Bijective (((u.push f).app p).f k) := by
  refine bijective_iff_has_inverse.mpr ⟨(((u.binv h).push f).app p).f k, ?_, ?_⟩
  · intro x
    change ((((u.binv h).push f).comp (u.push f)).app p).f k x = _
    rw [← push_comp, binv_comp, push_id]; rfl
  · intro x
    change (((u.push f).comp ((u.binv h).push f)).app p).f k x = _
    rw [← push_comp, comp_binv, push_id]; rfl

namespace Arrow
variable {A : CxSh X} {B : CxSh X'} {u : A.Arrow B}

lemma push_post {C : CxSh X'} (v : B.Hom C) (u : A.Arrow B)
    (h : i.comp g = f.comp u.base) :
    (v.push g).arrow.comp (u.push _ _ _ h) = (v.arrow.comp u).push _ _ _
      (show i.comp g = f.comp (u.base.comp (.id _)) by rw [Geom.comp_id, h]) := by
  rw [Hom.arrow_push, push_comp]
  exact push_congr rfl (i.comp_id) _ _

lemma push_pre {C : CxSh X} (u : A.Arrow B) (v : C.Hom A)
    (h : i.comp g = f.comp u.base) :
    (u.push _ _ _ h).comp (v.push f).arrow = (u.comp v.arrow).push _ _ _
      (show i.comp g = f.comp ((Geom.id _).comp u.base) by rw [Geom.id_comp, h]) := by
  rw [Hom.arrow_push, push_comp]
  exact push_congr rfl (i.id_comp) _ _

lemma push_hom (u : A.Arrow B) (h : i.comp g = f.comp u.base) :
    (u.hom.push g).arrow.comp (Geom.pushBcArrow h A) = u.push _ _ _ h := by
  rw [Geom.pushBcArrow, push_post]
  exact push_congr (hom_comp_pullCxArrow u) rfl _ _

end Arrow
end CxSh

namespace Geom

variable {A : CxSh X} {B : CxSh X'}

lemma pushBcArrow_naturality (h : i.comp g = f.comp j) {C : CxSh X} (v : A.Hom C) :
    ((j.pullCxHom v).push g).arrow.comp (pushBcArrow h A) =
      (pushBcArrow h C).comp (v.push f).arrow := by
  unfold pushBcArrow
  rw [CxSh.Arrow.push_post, CxSh.Arrow.push_pre]
  exact CxSh.Arrow.push_congr (pullCxArrow_square j v) rfl _ _

namespace PushBaseChange

lemma iff_arrow (h : i.comp g = f.comp j) (u : A.Arrow B)
    (e : u.base = j) (hu : u.IsPull) :
    PushBaseChange h A ↔ (u.push f g i (by rw [e]; exact h)).IsPull := by
  subst j
  rw [← CxSh.Arrow.push_hom]
  exact forall_congr' fun p => forall_congr' fun k =>
    ((u.hom.push_bijective hu g p k).of_comp_iff' _).symm

lemma arrow {h : i.comp g = f.comp j} (H : PushBaseChange h A)
    (u : A.Arrow B) (e : u.base = j) (hu : u.IsPull) :
    (u.push f g i (by rw [e]; exact h)).IsPull :=
  (iff_arrow h u e hu).mp H

lemma id (f : Geom X Y) :
    PushBaseChange ((id_comp f).trans (comp_id f).symm) A := by
  rw [iff_arrow _ (.id A) (show _ = Geom.id _ from rfl) CxSh.Arrow.isPull_id, CxSh.Arrow.push_id]
  exact CxSh.Arrow.isPull_id

variable {X'' : Site} {Y'' : Site} {f'' : Geom X'' Y''} {k : Geom X'' X'} {l : Geom Y'' Y'}
variable {h : i.comp g = f.comp j} {h' : l.comp f'' = g.comp k}

lemma horiz_iff (h : i.comp g = f.comp j) (h' : l.comp f'' = g.comp k) :
    PushBaseChange (BaseChange.paste_horiz h h') A ↔ ((pushBcArrow h' _).comp (pushBcArrow h A)).IsPull := by
  unfold pushBcArrow
  rw [CxSh.Arrow.push_comp]
  exact iff_arrow (BaseChange.paste_horiz h h') ((k.pullCxArrow _).comp (j.pullCxArrow A)) rfl
    ((k.isPull_pullCxArrow _).comp (j.isPull_pullCxArrow _))

lemma horiz (H : PushBaseChange h A) (H' : PushBaseChange h' (j.pullCx A)) :
    PushBaseChange (BaseChange.paste_horiz h h') A :=
  (horiz_iff ..).mpr (CxSh.Arrow.IsPull.comp H' H)

lemma of_horiz (H : PushBaseChange h A) (HH : PushBaseChange (BaseChange.paste_horiz h h') A) :
    PushBaseChange h' (j.pullCx A) :=
  CxSh.Arrow.IsPull.of_comp H ((horiz_iff h h').mp HH)

lemma at_horiz (H' : PushBaseChange h' (j.pullCx A))
    (HH : PushBaseChange (BaseChange.paste_horiz h h') A) (p : Y''.pt) :
    ∀ d, Bijective (((pushBcArrow h A).app (l p)).f d) :=
  fun d => ((H' p d).of_comp_iff' _).mp ((horiz_iff h h').mp HH p d)

lemma derived (H : PushBaseChange h A)
    (hf : (f.pushToR A).Qiso) (hg : (g.pushToR (j.pullCx A)).Qiso) :
    BaseChange h A := by
  change ((j.pullCxArrow A).Rpush _ _ _ h).Qiso
  apply hf.arrow.cancel_right
  rw [← CxSh.Arrow.pushToR]
  exact hg.arrow.comp (fun p => Cx.Hom.qiso_of_bijective _ (H p))

end PushBaseChange
end Geom
end OAI.NumberTheory.Transcendence
