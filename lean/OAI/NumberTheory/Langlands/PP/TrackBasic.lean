module

public import OAI.NumberTheory.Langlands.PP.Track

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

variable {C : Ac} {S : PP C} {X Y : C}

namespace Mark

@[simp] theorem iso (m : S.Mark) (e : IsoA X Y) :
    S.map e.hom (m X) = m Y := by
  refine le_antisymm (m.stable _) ?_
  rw [S.map_hom]
  exact S.map_le_iff.mp (m.stable _)

end Mark

namespace Track

theorem ext_marks {s t : S.Track} (h : s.lo = t.lo) (k : s.hi = t.hi) : s = t := by
  cases s; cases t; congr

variable (t : S.Track)

@[simp] theorem grade_val (x : t.pp.pred X) : t.grade x.val = x := by
  apply ext
  rw [val_grade, inf_eq_left.mpr x.upper, sup_eq_left.mpr x.lower]

theorem val_grade' (p : S.pred X) :
    (t.grade p).val = (p ⊔ t.lo X) ⊓ t.hi X := by
  rw [val_grade, sup_comm, sup_comm p, sup_inf_assoc_of_le _ (t.le X)]

@[simp] theorem grade_bot : t.grade (⊥ : S.pred X) = ⊥ := by
  apply ext
  simp

@[simp] theorem grade_top : t.grade (⊤ : S.pred X) = ⊤ := by
  apply ext
  rw [val_grade', top_sup_eq, top_inf_eq, val_top]

theorem grade_mono : Monotone (t.grade (X := X)) :=
  fun _ _ h => val_le.mp (sup_le_sup (inf_le_inf h le_rfl) le_rfl)

theorem grade_inc (f : Mor X Y) {p : S.pred X} {q : S.pred Y} (h : S.map f p ≤ q) :
    t.pp.map f (t.grade p) ≤ t.grade q := by
  rw [← val_le, val_map, val_grade, val_grade, S.map_sup]
  refine sup_le (sup_le (le_sup_of_le_left ?_) ((t.lo.stable f).trans le_sup_right))
    le_sup_right
  exact le_inf ((S.map_mono f inf_le_left).trans h)
    ((S.map_mono f inf_le_right).trans (t.hi.stable f))

theorem val_map_iso (e : IsoA X Y) (x : t.pp.pred X) :
    (t.pp.map e.hom x).val = S.map e.hom x.val := by
  rw [val_map, ← t.lo.iso e, sup_eq_left.mpr (S.map_mono _ x.lower)]

end Track
end OAI.NumberTheory.Langlands.PP
