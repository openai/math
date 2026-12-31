module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Rotor
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Heart

/-!
# Lifting the sustained summand through a display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open CategoryTheory

variable {C D : TriCat.{0}} {F : C ⥤ D} {P : Price C} {Q : Price D}
variable {p : ℝ} {X Y Z : C}

private def knot (F : C ⥤ D) {f : X ⟶ Y} (k : Knot f) : Knot (F.map f) where
  mid := F.obj k.mid
  q := F.map k.q
  j := F.map k.j
  fac := by rw [← F.map_comp, k.fac]

private theorem exists_knot (h : P.Display Q F) (f : X ⟶ Y)
    (x : P.High p X ∧ P.Low (p + 1) X) (y : P.High p Y ∧ P.Low (p + 1) Y) :
    ∃ k : Knot f, (knot F k).Cancels := by
  obtain ⟨K, I,R,e,a,b,t,g,ae,bt⟩ := Cuts.heart_factor (P := P.toCuts)
      (p := p) (X := ⟨X, x⟩) (Y := ⟨Y, y⟩) (.heart f)
  let k : Knot f := ⟨I.val, a.unheart, b.unheart, congrArg Mor.unheart g⟩
  let j := knot F k
  refine ⟨k, fun {m} w => ?_⟩
  apply Q.lift_ext (h.exact bt) (h.low R.2.2) (h.high I.2.1)
  apply Q.desc_ext (h.exact ae) (h.high K.2.1) (h.low y.2)
  change j.q ≫ m ≫ j.j = j.q ≫ 𝟙 _ ≫ j.j
  rw [w, Category.id_comp, j.fac]

private theorem link (h : P.Display Q F) {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : Knot f} {l : Knot g} (a : (knot F k).Cancels) (b : (knot F l).Cancels)
    (r : Splice (F.map f) (F.map g)) : IsIso (k.j ≫ l.q) := by
  have := h.reflectsIsomorphisms
  have : IsIso (F.map (k.j ≫ l.q)) := by
    rw [F.map_comp]
    exact Knot.isIso_link _ _ a b r
  exact isIso_of_reflects_iso _ F

/-- Four arrows suffice for sustaining the steady part. -/
theorem Rotor.lift {A B : C} (h : P.Display Q F)
    {e : A ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ B}
    (a : P.High p A ∧ P.Low (p + 1) A)
    (x : P.High p X ∧ P.Low (p + 1) X)
    (y : P.High p Y ∧ P.Low (p + 1) Y)
    (z : P.High p Z ∧ P.Low (p + 1) Z)
    (b : P.High p B ∧ P.Low (p + 1) B)
    (u : Splice (F.map e) (F.map f))
    (v : Splice (F.map f) (F.map g))
    (w : Splice (F.map g) (F.map k)) :
    Nonempty (Rotor f g) := by
  obtain ⟨E, e'⟩ := exists_knot h e a x
  obtain ⟨S, f'⟩ := exists_knot h f x y
  obtain ⟨T, g'⟩ := exists_knot h g y z
  obtain ⟨K, k'⟩ := exists_knot h k z b
  have := link h e' f' u
  have := link h f' g' v
  have := link h g' k' w
  exact ⟨Knot.rotor E S T K⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
