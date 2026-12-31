module

public import OAI.NumberTheory.Langlands.PP.TrackBasic
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Induced cylinders on a subquotient

Assume the two endpoints are stable under cylinders.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {S : PP C} (T : TensorPP S.toRawPP)
variable {X : C}

/-- A mark respects cylinders. -/
def CylMark (m : S.Mark) : Prop :=
  ∀ X Y, T.cyl Y (m X) = m (X ⊗ₒ Y)

section

variable (t : S.Track) (hl : T.CylMark t.lo) (hu : T.CylMark t.hi)

/-- Cylinders on a subquotient, if the endpoints respect cylinders. -/
def track : TensorPP t.pp.toRawPP where
  cyl Y {X} p :=
    ⟨T.cyl Y p.val, by rw [← hl]; exact (T.cylHom Y).mono p.lower,
      by rw [← hu]; exact (T.cylHom Y).mono p.upper⟩
  cyl_top _ := t.ext (hu ..)
  cyl_bot _ := t.ext (hl ..)
  cyl_sup _ _ _ _ := t.ext (T.cyl_sup ..)
  cyl_inf _ _ _ _ := t.ext (T.cyl_inf ..)
  cyl_map _ _ _ _ _ := t.ext (by
    change T.cyl _ (t.pp.map _ _).val = _
    rw [PP.Track.val_map, T.cyl_sup, T.cyl_map, hl]
    rfl)
  cyl_pre _ _ _ _ _ := t.ext (by
    change T.cyl _ (t.pp.pre _ _).val = _
    rw [PP.Track.val_pre, T.cyl_inf, T.cyl_pre, hu]
    rfl)
  cyl_nat g x := by
    apply PP.Track.val_le.mp
    rw [PP.Track.val_map]
    exact sup_le (T.cyl_nat _ _) (PP.Track.Cut.lower _)
  cyl_assoc x Y Z := t.ext (by
    rw [PP.Track.val_map_iso]
    exact T.cyl_assoc x.val Y Z)
  cyl_unit x := t.ext (by
    rw [PP.Track.val_map_iso]
    exact T.cyl_unit x.val)

@[simp] theorem val_track_cyl (Y) (p : t.pp.pred X) :
    ((T.track t hl hu).cyl Y p).val = T.cyl Y p.val := rfl

@[simp] theorem val_track_lcyl (Y) (p : t.pp.pred X) :
    ((T.track t hl hu).lcyl Y p).val = T.lcyl Y p.val := by
  rw [lcyl, PP.Track.val_map_iso]
  rfl

@[simp] theorem val_track_rect {Y} (p : t.pp.pred X) (q : t.pp.pred Y) :
    ((T.track t hl hu).rect p q).val = T.rect p.val q.val := by
  simp only [rect, PP.Track.val_inf, val_track_cyl, val_track_lcyl]

theorem track_cyl_grade (Y) (p : S.pred X) :
    (T.track t hl hu).cyl Y (t.grade p) = t.grade (T.cyl Y p) := by
  apply PP.Track.ext
  simp only [val_track_cyl, PP.Track.val_grade, T.cyl_sup, T.cyl_inf, hl _ _, hu _ _]

end

end OAI.NumberTheory.Langlands.TensorPP
