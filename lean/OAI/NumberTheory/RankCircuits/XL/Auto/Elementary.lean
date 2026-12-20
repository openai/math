module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Elementary matrices; generation of SL₂ over local rings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto



namespace GL2

variable {R : Type*} [CommRing R]
variable (u : Rˣ) (x : R)

lemma turn_mul_upper : turn * upper x = lower (-x) * turn := by ext <;> simp

lemma turn_mul_lower : turn * lower x = upper (-x) * turn := by ext <;> simp

lemma turn_mul_diagA : turn * diagA u = diagD u * turn := by ext <;> simp

lemma turn_mul_diagD : turn * diagD u = diagA u * turn := by ext <;> simp

lemma diagA_mul_upper :
    diagA u * upper x = upper (u * x) * diagA u := by ext <;> simp

lemma diagD_mul_lower :
    diagD u * lower x = lower (u * x) * diagD u := by ext <;> simp

lemma upper_mul_diagD :
    upper x * diagD u = diagD u * upper (u * x) := by ext <;> simp [mul_comm]

lemma lower_mul_diagA :
    lower x * diagA u = diagA u * lower (u * x) := by ext <;> simp [mul_comm]

lemma diagA_mul_lower :
    diagA u * lower x = lower (↑(u⁻¹) * x) * diagA u := by simp [lower_mul_diagA]

lemma diagD_mul_upper :
    diagD u * upper x = upper (↑(u⁻¹) * x) * diagD u := by simp [upper_mul_diagD]

lemma commute_diagA_diagD (v : Rˣ) :
    Commute (diagA u) (diagD v) := by
  unfold Commute SemiconjBy
  ext <;> simp

lemma ext_of_acd {g h : GL2 R} (hc : IsUnit g.c) (a : g.a = h.a)
    (c : g.c = h.c) (d : g.d = h.d) (e : det g = det h) :
    g = h := by
  refine GL2.ext a ?_ c d
  apply hc.mul_right_cancel
  have := congrArg Units.val e
  simpa [val_det, ← a, ← c, ← d] using this

lemma ext_of_abc {g h : GL2 R} (ha : IsUnit g.a) (a : g.a = h.a)
    (b : g.b = h.b) (c : g.c = h.c) (e : det g = det h) :
    g = h := by
  refine GL2.ext a b c ?_
  apply ha.mul_left_cancel
  have := congrArg Units.val e
  simpa [val_det, ← a, ← b, ← c] using this

variable (g : GL2 R)

lemma factor_of_c (hc : IsUnit g.c) (h : det g = 1) :
    ∃ x y, g = upper x * lower g.c * upper y := by
  obtain ⟨x,hx⟩ := hc.dvd (a := g.a - 1)
  obtain ⟨y,hy⟩ := hc.dvd (a := g.d - 1)
  refine ⟨x,y,ext_of_acd hc ?_ ?_ ?_ ?_⟩
  · simp; linear_combination hx
  · simp
  · simp; linear_combination hy
  · simp [h]

lemma units_of_c_zero (hc : g.c = 0) : IsUnit g.a ∧ IsUnit g.d := by
  simpa [hc] using g.unit

lemma factor_of_a (ha : IsUnit g.a) :
    ∃ x y v, g = lower x * (diagA ha.unit * diagD v) * upper y := by
  obtain ⟨x,hx⟩ := ha.dvd (a := g.c)
  obtain ⟨y,hy⟩ := ha.dvd (a := g.b)
  refine ⟨x,y,ha.unit⁻¹ * det g,ext_of_abc ha ?_ ?_ ?_ ?_⟩
  · simp [-map_mul]
  · simp [-map_mul, hy]
  · simp [-map_mul, hx, mul_comm]
  · simp

lemma factor_upper (hc : g.c = 0) :
    ∃ u v y, g = diagA u * diagD v * upper y := by
  obtain ⟨a,d⟩ := units_of_c_zero g hc
  obtain ⟨y,h⟩ := a.dvd (a := g.b)
  refine ⟨a.unit,d.unit,y,?_⟩
  ext <;> simp [hc,h]

variable [IsLocalRing R]

lemma units_or :
    (IsUnit g.a ∧ IsUnit g.d) ∨ (IsUnit g.b ∧ IsUnit g.c) := by
  have u := g.unit
  rw [sub_eq_add_neg] at u
  simpa using IsLocalRing.isUnit_or_isUnit_of_isUnit_add u

lemma isUnit_a_or_c : IsUnit g.a ∨ IsUnit g.c :=
  g.units_or.imp And.left And.right

lemma isUnit_d_or_c : IsUnit g.d ∨ IsUnit g.c :=
  g.units_or.imp And.right And.right

lemma exists_lower_isUnit_c :
    ∃ x : R, IsUnit (lower x * g).c := by
  by_cases hc : IsUnit g.c
  · exact ⟨0,by simpa⟩
  have ha := g.isUnit_a_or_c.resolve_right hc
  have u : IsUnit (-g.c + (lower 1 * g).c) := by simpa [add_comm g.a]
  exact ⟨1, (IsLocalRing.isUnit_or_isUnit_of_isUnit_add u).resolve_left (by simpa)⟩

lemma factor_SL (h : det g = 1) :
    ∃ w x y z, g = lower w * (upper x * lower y * upper z) := by
  obtain ⟨w,u⟩ := exists_lower_isUnit_c g
  obtain ⟨x,z,hxz⟩ := factor_of_c _ u (by simp [h])
  exact ⟨-w,x,(lower w * g).c,z,by rw [lower_neg, ← hxz, inv_mul_cancel_left]⟩

/-- Subgroup containing the elementary matrices contains SL₂. -/
lemma SL_mem (h : det g = 1) (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H) :
    g ∈ H := by
  obtain ⟨w,x,y,z,rfl⟩ := factor_SL g h
  exact H.mul_mem (l w) (H.mul_mem (H.mul_mem (u x) (l y)) (u z))

lemma mem_of_diagA (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H)
    (a : diagA (det g) ∈ H) : g ∈ H := by
  have m := SL_mem ((diagA (det g))⁻¹ * g) (by simp) H u l
  simpa using H.mul_mem a m

end GL2

end OAI.NumberTheory.RankCircuits.XL.Auto
