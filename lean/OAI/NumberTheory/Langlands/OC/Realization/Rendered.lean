module

public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
import OAI.NumberTheory.Langlands.OC.RealizationBasic

/-!
Rendering global matrices at their own places.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} (v : Place F) [(B.place F v).Central]

abbrev rendered (A C : Wire s) (M : Mat A.space C.space F) :=
  (B.place F v).showing (r.obj A) (r.obj C) (r.map A C M)

variable {A C D X Y : Wire s} {M N : Mat A.space C.space F}

theorem rendered_zero (g : A.space.grade = C.space.grade) :
    r.rendered v A C 0 = 0 := by
  rw [rendered, (r.good F).zero g, Arith.Place.showing_zero]

variable [PathAPI]

theorem visible (h : M.Admissible) :
    (B.place F v).Visible (r.obj A) (r.obj C) (r.map A C M) := by
  obtain ⟨m, b⟩ := h
  exact (B.place F v).visible_of_split ((r.good F).budget b) (r.split m v)

theorem rendered_add (h : M.Admissible) (k : N.Admissible) :
    r.rendered v A C (M+N) = r.rendered v A C M + r.rendered v A C N := by
  rw [rendered, (r.good F).add h k]
  exact Arith.Rendering.showArrow_add (r.visible v h) (r.visible v k)

theorem rendered_sub (h : M.Admissible) (k : N.Admissible) :
    r.rendered v A C (M-N) = r.rendered v A C M - r.rendered v A C N := by
  rw [eq_sub_iff_add_eq, ← r.rendered_add v (h.sub k) k, sub_add_cancel]

theorem rendered_seq {Z : Mat C.space D.space F} (h : M.Admissible) (k : Z.Admissible) :
    r.rendered v A D (M.seq Z) = r.rendered v A C M ≫ₐ r.rendered v C D Z := by
  rw [rendered, (r.good F).seq (B := C) h k]
  exact (B.place F v).showing_seq (r.visible v h) (r.visible v k)

theorem rendered_tensor [B.R.SlopeTensor] {Z : Mat X.space Y.space F}
    (h : M.Admissible) (k : Z.Admissible) :
    r.rendered v (.pair A X) (.pair C Y) (M.tensor Z) =
      r.rendered v A C M ⊗ₐ r.rendered v X Y Z := by
  rw [rendered, (r.good F).tensor h k]
  exact (B.place F v).showing_tensor (r.visible v h) (r.visible v k)

theorem rendered_bound (h : M.Admissible) {t} (a : (M.atPlace v).AtMost t) :
    (B.place F v).HasBound (r.rendered v A C M) t := by
  rcases s.U.mem_or_compl_mem {i | M i = 0} with z|n
  · rw [rendered, (r.good F).congr h (N := 0) z, (r.good F).zero h.grade, Arith.Place.showing_zero]
    exact (B.place F v).hasBound_zero ..
  have e := (h.atMost_iff n v t).mp a
  exact ((B.place F v).hasBound_showing ((r.good F).budget h.budget)
    (r.split M.divisor v)).mono e

end Realization
end OAI.NumberTheory.Langlands.OC
