module

public import OAI.NumberTheory.Langlands.Price.Product.ProductDef
public import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Products: upper mass bound
-/

public section

namespace OAI.NumberTheory.Langlands.Price.Product

open CategoryTheory

variable {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
  {F : C ⥤ D ⥤ E}

lemma flip (h : P.Product Q R F) : Q.Product P R F.flip where
  left := h.right
  right := h.left
  charge _ _ := (h.charge ..).trans (mul_comm ..)
  ge _ _ _ _ y x := by rw [add_comm]; exact h.ge x y
  low _ _ _ _ y x := by rw [add_comm]; exact h.low x y

lemma mass_le (h : P.Product Q R F) (X Y) :
    R.mass ((F.obj X).obj Y) ≤ P.mass X * Q.mass Y := by
  apply Q.le_of_narrow (f := fun Y => R.mass ((F.obj X).obj Y)) (g := fun Y => _ * Q.mass Y)
  · exact fun _ _ _ _ t => R.mass_triangle (t.ext.map (h.right X))
  · intro _ A B C t
    rw [Q.mass_split t, mul_add]
  intro q d Y hd lt band
  have s : P.Sends (R.scale 1 (-q)) (F.flip.obj Y) d := by
    constructor
    · intro p X x
      rw [R.scale_ge, show p-d - -q = p+(q-d) by ring]
      exact h.ge x (Q.high_ge band.1)
    · intro p X x
      rw [R.scale_low, show p+d - -q = p+(q+d) by ring]
      exact h.low x band.2
  have z (A : C) :
      ‖(R.scale 1 (-q)).Z ((F.flip.obj Y).obj A)‖ ≤ Q.mass Y * P.mass A := by
    change ‖(R.scale 1 (-q)).Z ((F.obj A).obj Y)‖ ≤ _
    rw [R.scale_norm_Z one_pos, h.charge, norm_mul, one_mul, mul_comm]
    exact mul_le_mul (Q.norm_Z_le_mass Y) (P.norm_Z_le_mass A) (norm_nonneg _) (Q.mass_nonneg Y)
  rw [mul_comm (P.mass X)]
  have k := s.mass_upper (h.left Y) hd.le lt z X
  rw [R.scale_mass one_pos, one_mul] at k
  exact k

lemma mapBounded (h : P.Product Q R F) (Y) : P.MapBounded R (F.flip.obj Y) where
  mass := ⟨Q.mass Y, fun X => (h.mass_le X Y).trans (mul_comm ..).le⟩
  phase := by
    obtain ⟨a,b,ha,hb⟩ := Q.bounded Y
    refine ⟨max (-a) b, ?_⟩
    constructor
    · intro p X x r hr
      exact h.ge x (Q.high_ge ha) (by linarith [le_max_left (-a) b])
    · intro p X x
      exact R.low_mono (h.low x hb) (by linarith [le_max_right (-a) b])

end OAI.NumberTheory.Langlands.Price.Product
