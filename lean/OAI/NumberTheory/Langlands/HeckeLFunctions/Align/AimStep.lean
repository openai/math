module

public import OAI.NumberTheory.Langlands.Aim

/-!
# Aiming at twice a square
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open Analysis.Langlands
open FundamentalCurve Forms Pairing ED

lemma square_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {a}
    (h : dist x y ≤ a) :
    dist (PSquare.sq ℝ x) (PSquare.sq ℝ y) ≤ 2*a*(a + ‖y‖) := by
  have ha : 0 ≤ a := dist_nonneg.trans h
  rw [dist_eq_norm,PSquare.sq_sub_sq]
  apply (PSquare.norm_mul_le ..).trans
  have n : ‖x‖ ≤ a + ‖y‖ := (norm_le_norm_add_norm_sub y x).trans (by
    rw [dist_comm,dist_eq_norm] at h; linarith)
  have p : ‖x+y‖ ≤ 2*(a+‖y‖) := (norm_add_le ..).trans (by linarith)
  convert mul_le_mul (dist_eq_norm x y ▸ h : ‖x-y‖ ≤ a) p (norm_nonneg _) ha using 1
  ring

variable [Division] {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n} {m : Marking K b}
variable {d : Type} [Fintype d]

public lemma Aim.step {p : Framed k d (K.A b)} {r} (hr : Represents K b p r)
    {x : d → GaussRat} {v : K.V n} {a}
    (h : dist (m.point (r x)) (m.vector v) ≤ a) :
    Aim m p (shapeStep x) (2 • PSquare.sq ℝ v) (4*a*(a + ‖v‖)) := by
  refine ⟨_,hr,?_⟩
  rw [shapeStep,two_smul,two_smul,map_add,map_add,map_add,
    Square.map_sq,m.mark_sq,m.goal_sq]
  have hy := square_error h
  rw [m.norm_vector] at hy
  apply (dist_add_add_le ..).trans ((add_le_add hy hy).trans (le_of_eq _))
  ring

public lemma Aim.one_leg {p : Framed k d (K.A b)} {i : Fin n}
    (hp : ∀ y, p.phi y ∈ K.leg b i)
    {x : d → GaussRat} {v : K.H} {a}
    (h : dist (m.put (p.phi x)) (m.embed v) ≤ a) :
    Aim m p (shapeStep x) (Tens.single i (2 • PSquare.mul ℝ v v)) (4*a*(a + ‖v‖)) := by
  let r := p.phi.codRestrict _ hp
  have hr : Represents K b p ((K.single b i).comp r) := fun y => K.total_single _ _ (r y)
  have he : dist (m.point (K.single b i (r x))) (m.vector (Legs.single ℝ i v)) ≤ a := by
    rw [m.dist_single]; exact h
  have m := Aim.step hr (x := x) he
  rw [Legs.norm_single] at m
  rw [map_nsmul,Tens.single_mul]
  exact m

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
