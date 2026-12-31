module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! # Congruence of gauges -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

variable {n : ℕ} {E E' R S : Type}
  [CommRing R] [CommRing S]

/-- Congruence of matrices mod ideal. -/
def Congr (I : Ideal R) (x y : Gauge n E R) : Prop :=
  map (Ideal.Quotient.mk I) x = map (Ideal.Quotient.mk I) y

variable {I J : Ideal R} {L : Ideal S} {x y z w : Gauge n E R}

lemma congr_iff :
    Congr I x y ↔ ∀ e i j, matrix x e i j - matrix y e i j ∈ I := by
  rw [Congr, ← matrix_injective.eq_iff, matrix_map, matrix_map, funext_iff]
  refine forall_congr' fun e => ?_
  rw [← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j =>
    Ideal.Quotient.eq (I := I) (x := matrix x e i j) (y := matrix y e i j)

namespace Congr

@[refl, simp] lemma refl (I : Ideal R) (x : Gauge n E R) : Congr I x x := rfl

@[symm] lemma symm (h : Congr I x y) : Congr I y x := Eq.symm h

@[trans] lemma trans (h : Congr I x y) (h' : Congr I y z) : Congr I x z :=
  Eq.trans h h'

lemma mul (h : Congr I x y) (h' : Congr I z w) : Congr I (x * z) (y * w) := by
  rw [Congr, map_mul, map_mul, h, h']

lemma inv (h : Congr I x y) : Congr I (x⁻¹) (y⁻¹) := by
  rw [Congr, map_inv, map_inv, h]

lemma mono (h : Congr I x y) (le : I ≤ J) : Congr J x y :=
  congr_iff.mpr fun e i j => le (congr_iff.mp h e i j)

end Congr

@[simp] lemma congr_bot : Congr ⊥ x y ↔ x = y := by
  rw [congr_iff, ← matrix_injective.eq_iff]
  simp only [Ideal.mem_bot, sub_eq_zero, funext_iff, Matrix.ext_iff]

lemma congr_shiftMap (s : E ≃ E') (g : R →+* S) :
    Congr L (shiftMap s g x) (shiftMap s g y) ↔ Congr (L.comap g) x y := by
  rw [congr_iff, congr_iff, matrix_shiftMap, matrix_shiftMap, s.forall_congr_left]
  simp only [MatFamily.shiftMap_apply, Ideal.mem_comap,
    map_sub]
  rfl

lemma congr_map (g : R →+* S) :
    Congr L (map g x) (map g y) ↔ Congr (L.comap g) x y :=
  congr_shiftMap ..

lemma Congr.shiftMap (h : Congr I x y) (s : E ≃ E') (g : R →+* S)
    (le : I ≤ L.comap g) :
    Congr L (Gauge.shiftMap s g x) (Gauge.shiftMap s g y) :=
  (congr_shiftMap ..).mpr (h.mono le)

lemma Congr.map (h : Congr I x y) (g : R →+* S) (le : I ≤ L.comap g) :
    Congr L (Gauge.map g x) (Gauge.map g y) :=
  h.shiftMap _ g le

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
