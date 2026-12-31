module

public import OAI.NumberTheory.Langlands.Price.Display

/-!
# Short-overlap detection by a display
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Display
open CategoryTheory Limits

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
    {X Y : C} {a b : ℝ}

/-- A morphism with less than one turn of backwards phase overlap
is detected by a display. -/
theorem short_zero (h : P.Display Q F) (x : P.High a X) (y : P.Low (a+1) Y)
    {f : X ⟶ Y} (z : F.map f = 0) : f = 0 := by
  obtain ⟨Z, g, t⟩ := C.cone f
  obtain ⟨A, B, hi, lo, i, p, u⟩ := P.exists_cut (a+1) Z
  -- After display, g has a retraction k, which factors through p.
  obtain ⟨k, hk⟩ := (h.exact t).zero_iff.1.mp z
  obtain ⟨j, hj⟩ := Q.desc (h.exact u) (h.high hi) (h.low y) k
  have left : F.map (g ≫ p) ≫ j = 𝟙 _ := by
    rw [F.map_comp, Category.assoc, hj, hk]
  have right : j ≫ F.map (g ≫ p) = 𝟙 _ := by
    apply Q.desc_ext (h.exact u) (h.high hi) (Q.low_mono (h.low lo) (by linarith))
    apply Q.desc_ext (h.exact t) (h.high x) (h.low lo)
    rw [← Category.assoc (F.map g), ← F.map_comp,
      ← Category.assoc, left]
    simp
  have : IsIso (g ≫ p) :=
    @Functor.ReflectsIsomorphisms.reflects _ _ _ _ _ h.reflectsIsomorphisms _ _ _
      ⟨j, left, right⟩
  rw [← cancel_mono (g ≫ p), t.comp_assoc, zero_comp, zero_comp]

theorem regular (h : P.Display Q F) (r : Q.Regular) : P.Regular := by
  intro X t
  have e (u) : P.mass (P.lower u X) = Q.mass (Q.lower u (F.obj X)) := by
    rw [← h.mass]
    exact (Q.mass_iso (h.lower u X).some).symm
  simp_rw [e]
  exact r _ _

end OAI.NumberTheory.Langlands.Price.Display
