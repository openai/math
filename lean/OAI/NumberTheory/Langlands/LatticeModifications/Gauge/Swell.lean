module

public import OAI.NumberTheory.Langlands.LatticeModifications.Neumann

/-!
# Recovery from approximate inverses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

variable {n : ℕ} {E R S : Type} [NormedCommRing R] [NormedCommRing S]
  [IsUltrametricDist R] [IsUltrametricDist S] [CompleteSpace R] [CompleteSpace S]
  [NormOneClass R] {a b : ℝ}


lemma from_right_inv (x y : MatFamily n E R)
    (h : MatFamily.Pole (1 - x * y) (-b)) (hb : 0 < b) :
    ∃ g, matrix g = x := by
  obtain ⟨z,-,hz⟩ := Pole.one.perturb le_rfl hb (z := x*y) (by rwa [map_one])
  let w := y * matrix z⁻¹
  have e : x * w = 1 := by
    unfold w
    rw [ ← mul_assoc, ← hz,matrix_mul_matrix_inv]
  exact ⟨ofMatrix x w e (funext fun i => mul_eq_one_comm.mp (congrFun e i)),rfl⟩

/-- In a subring, if both a gauge and its inverse are approximated
deeply enough, each approximant is invertible. -/
lemma Pole.recover (f : R →+* S) (hf : ∀ w, ‖f w‖ = ‖w‖)
    {z : Gauge n E S} (hz : z.Pole a) (ha : 0 ≤ a) (hb : a < b)
    {x y : MatFamily n E R}
    (hx : MatFamily.Pole (matrix z - MatFamily.map f x) (-b))
    (hy : MatFamily.Pole (matrix z⁻¹ - MatFamily.map f y) (-b)) :
    ∃ g, matrix g = x ∧ z.Agrees (Gauge.map f g) (b-2*a) := by
  have hp : (MatFamily.map f y).Pole a := by
    simpa using hz.2.sub (hy.mono (by linarith))
  have e : (MatFamily.map f (1-x*y)).Pole (-(b-a)) := by
    rw [map_sub,map_one,map_mul,← matrix_mul_matrix_inv z]
    apply MatFamily.Pole.trans (y := matrix z * MatFamily.map f y)
    · rw [← mul_sub]; exact (hz.1.mul hy).mono (by linarith)
    · rw [← sub_mul]; exact (hx.mul hp).mono (by linarith)
  obtain ⟨g,rfl⟩ := from_right_inv x y (fun i j k => by rw [← hf]; exact e i j k) (sub_pos.mpr hb)
  obtain ⟨g',hg',he⟩ := hz.perturb ha hb hx
  exact ⟨g,rfl,(matrix_injective (a₂ := Gauge.map f g) he : g' = _) ▸ hg'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
