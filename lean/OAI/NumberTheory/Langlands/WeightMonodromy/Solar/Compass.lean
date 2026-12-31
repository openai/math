module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route
public import OAI.NumberTheory.Langlands.Bose.Body.BodyOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input
public import OAI.NumberTheory.Langlands.LMS.Beacon.Screen
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Surface
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Triangular

/-!
# Square beacon
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor LMS _root_.MeasureTheory Real

variable {R V : Type} [CommRing R] {O : Office R V}

private lemma plate_route [ThreadAPI] [PolygonAPI] [HomogeneityAPI] (O : Office R V)
    (A : Row Wires) (B : ℝ → Body) (C : Body)
    (e : ∀ t, 0 ≤ t → ∀ z, B t z = t * C z) :
    Route O (fun t => Ticket.plate R A (B t)) (A.rate * C.energy 0) where
  sound ht := {
    good j := by
      rw [Ticket.play_plate]
      exact ((O j).T.polygonLaw.good ..)
    rank j := by rw [Ticket.pt_plate, Model.rk_poly] }
  anchored ht := by rw [Ticket.play_plate]; exact O.star.T.anchored_polygon ..
  centered j _ _ := by rw [Ticket.pt_plate]; exact (O j).M.centered_poly ..
  start j := by
    rw [Ticket.pt_plate, ← (O j).M.poly_zero A, ← dist_eq_zero, ← sq_eq_zero_iff,
      Model.dist_sq_poly]
    simp [Body.energy, e 0 le_rfl]
  scale j _ _ hs ht := by
    rw [Ticket.pt_plate, Ticket.pt_plate, Model.dist_sq_poly]
    simp_rw [Body.energy, e _ hs, e _ ht, Body.zero_apply, sub_zero, ← sub_mul,
      mul_pow, integral_const_mul]
    ring

namespace Optics
variable [ThreadAPI] [PolygonAPI] [HomogeneityAPI] [MundaneAPI] (o : Optics O)

lemma cap_plate (A : Row Wires) (B : ℝ → Body) (C : Body)
    (e : ∀ t, 0 ≤ t → ∀ z, B t z = t * C z) :
    o.q.cap (fun j t => (O j).M.poly A (B t)) 0 := by
  have h := plate_route O A B C e
  exact o.admitted h (MundaneAPI.harvest h (fun _ _ => Ticket.stamp_plate O _ _))
    (fun _ _ _ => Ticket.pt_plate ..)

lemma cap_poly (A : Row Wires) (B : Body) :
    o.q.cap (fun j t => (O j).M.poly A (t • B)) 0 :=
  o.cap_plate _ _ B (fun _ ht _ => Body.smul_apply _ _ ht)

@[expose] def compass : Beacon o.q where
  trace A j := (O j).M.square A
  cap A := o.cap_plate A Body.square (Body.square 1) (by
    intro t ht z
    rw [Body.square_apply _ ht, Body.square_apply _ zero_le_one, one_mul])
  zero A := O.star.M.rk_poly ..
  act e j _ _ := (O j).M.polyLaw.act ..
  sum h j _ _ := (O j).M.polyLaw.sum ..
  mul A B j _ _ := (O j).M.polyLaw.mul ..

lemma triangular : o.compass.Triangular finiteReg := by
  intro A B e he t ht
  exact O.star.M.finiteReg_triangular e he t

lemma flat_poly (A : Row Wires) (B : Body) :
    o.compass.Flat (fun j t => (O j).M.poly A (t • B)) := by
  intro j s t r hs ht hr
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  unfold compass
  dsimp only [Model.square]
  rw [mul_pow, Model.dist_sq_poly, Model.dist_sq_poly]
  simp_rw [Body.energy, Body.smul_apply _ _ (mul_nonneg hr hs),
    Body.square_apply _ (mul_nonneg hr ht),
    Body.smul_apply _ _ hs, Body.square_apply _ ht, mul_assoc,
    ← mul_sub, mul_pow, integral_const_mul]
  ring

end Optics

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
