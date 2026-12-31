module

public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
public import OAI.NumberTheory.Langlands.Port.Tensor
import OAI.NumberTheory.Langlands.CylAction.Action
import OAI.NumberTheory.Langlands.Port.Pair

/-! # Ports on bounded lattices -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Place

variable {R : Arith} {v : R.Place} {A B C D : R.Bundle}

set_option backward.isDefEq.respectTransparency.types false in
/-- Passive amplification of a bounded lattice. -/
@[expose] def Port.lat (p : Port A.inB B.inB) (x : v.Lat A) : v.Lat B :=
  let t := Quotient.out p
  Lat.act t.iso (x.tensor 0)

namespace Port

set_option backward.isDefEq.respectTransparency.types false in
private def locAction (v : R.Place) : CylAction (fun X : R.B => v.Lat X) where
  map := Lat.act
  cyl _ _ x := x.tensor 0

private theorem locValid : (locAction v).Valid where
  refl := Lat.act_refl
  trans e f x := Lat.act_trans x e f
  natural f g x := (Lat.act_tensor x _ f g).trans (by rw [Lat.act_zero]; rfl)
  assoc x _ _ := (Lat.act_tAssoc x 0 0).trans (by rw [Lat.zero_tensor_zero]; rfl)
  unit := Lat.act_tRUnit

theorem lat_bmk (e : IsoA (A.tensor D).obj B.obj) (x : v.Lat A) :
    (bmk D e).lat x = Lat.act (Arith.isoObj e) (x.tensor 0) :=
  locValid.port_mk (X := A.inB) (Y := B.inB) D.inB (Arith.isoObj e) x

theorem lat_ofIso (e : IsoA A.inB B.inB) (x : v.Lat A) :
    (ofIso e).lat x = Lat.act e x :=
  locValid.port_ofIso e x

theorem lat_binl (D : R.Bundle) (x : v.Lat A) :
    (binl A D).lat x = x.tensor 0 :=
  locValid.port_inl (X := A.inB) x D.inB

@[simp] theorem lat_refl (x : v.Lat A) : (refl A.inB).lat x = x :=
  locValid.port_refl (X := A.inB) x

theorem lat_trans (p : BPort A B) (q : BPort B C) (x : v.Lat A) :
    (p.trans q).lat x = q.lat (p.lat x) :=
  locValid.port_trans p q x

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem lat_zero (p : BPort A B) : p.lat (0 : v.Lat A) = 0 := by
  simp only [lat, Lat.zero_tensor_zero, Lat.act_zero]

theorem lat_mono (p : BPort A B) : Monotone (p.lat (v := v)) :=
  fun _ _ h => Lat.act_mono _ (Form.tensor_mono h le_rfl)

theorem lat_move (p : BPort A B) (x : v.Lat A) (t : ℝ) :
    p.lat (x.move t) = (p.lat x).move t := by
  simp only [lat]
  erw [← Lat.form_inj, Lat.form_act, Lat.form_tensor, Lat.form_move, Form.shift_tensor]
  exact Form.shift_reframe ..

theorem lat_scalar (p : BPort A B) (t : ℝ) :
    p.lat (v.scalarLat _ t) = v.scalarLat _ t := by
  rw [Place.scalarLat, Place.scalarLat, lat_move, lat_zero]

open scoped Ac

set_option backward.isDefEq.respectTransparency.types false in
theorem lat_mk (D : R.Bundle) (e : IsoA (A.inB ⊗ₒ D.inB) B.inB) (x : v.Lat A) :
    (mk D.inB e).lat x = Lat.act e (x.tensor 0) :=
  lat_bmk (R.obj.iso e) x

theorem lat_inl (B : R.Bundle) (x : v.Lat A) :
    (inl A.inB B.inB).lat x = x.tensor 0 :=
  lat_binl B x

set_option backward.isDefEq.respectTransparency.types false in
theorem lat_inr (A : R.Bundle) (y : v.Lat B) :
    (inr A.inB B.inB).lat y = Lat.tensor 0 y := by
  rw [inr, lat_mk]
  exact Lat.act_tBraid ..

set_option backward.isDefEq.respectTransparency.types false in
theorem lat_tensor (p : BPort A C) (q : BPort B D) (x : v.Lat A) (y : v.Lat B) :
    (p.tensor q).lat (x.tensor y) = (p.lat x).tensor (q.lat y) :=
  through_tensor (C := R.B) v.Lat lat Lat.tensor (fun _ => 0) Lat.act
    (fun _ _ => Lat.zero_tensor_zero) Lat.act_refl
    (fun e f x => Lat.act_trans x e f) (fun e f x y => Lat.act_tensor x y e f)
    Lat.act_tAssoc Lat.act_tBraid lat_mk p q x y

end Port
end OAI.NumberTheory.Langlands
