module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open XL.Auto GL2
variable {R : Type*} [CommRing R]

/-- Can clear the lower-left entry by column operations. -/
class Pivot (R : Type*) [CommRing R] : Prop where
  clear : ∀ g : GL2 R, ∃ x y : R, (g * (upper x * lower y)).c = 0

lemma clear_iff (g : GL2 R) (x y : R) :
    (g * (upper x * lower y)).c = 0 ↔ g.c + (g.c*x+g.d)*y = 0 := by
  rw [← mul_assoc]; simp

instance fieldPivot (F : Type*) [Field F] : Pivot F where
  clear g := by
    by_cases h : g.d = 0
    · exact ⟨1,-1, by rw [clear_iff, h]; ring⟩
    exact ⟨0,-g.c/g.d, by rw [clear_iff, mul_zero, zero_add, mul_div_cancel₀ _ h]; ring⟩

lemma triangular {g : GL2 R} (h : g.c = 0) :
    ∃ t u z, g = scalar z * upper t * diagA u := by
  have hu := g.unit
  rw [h, mul_zero, sub_zero, IsUnit.mul_iff] at hu
  let v := hu.1.unit
  let z := hu.2.unit
  refine ⟨↑(z⁻¹)*g.b,z⁻¹*v,z,?_⟩
  ext <;> simp [h, ← mul_assoc, -map_mul] <;> rfl

lemma pivot_factor [Pivot R] (g : GL2 R) :
    ∃ z t u y x, g = scalar z * upper t * diagA u * lower y * upper x := by
  obtain ⟨x,y,h⟩ := Pivot.clear g
  obtain ⟨t,u,z,e⟩ := triangular h
  exact ⟨z,t,u,-y,-x,by rw [← e, lower_neg, upper_neg, ← mul_assoc g]; simp⟩

lemma turn_factor : (turn : GL2 R) = upper (-1) * lower 1 * upper (-1) := by
  ext <;> simp

lemma turn_four : (turn : GL2 R) * turn * turn * turn = 1 := by ext <;> simp

lemma lower_factor (x : R) :
    lower x = turn * upper (-x) * (turn * turn * turn) := by
  ext <;> simp

lemma diagD_factor (z : Rˣ) :
    diagD z = turn * diagA z * (turn * turn * turn) := by
  ext <;> simp

lemma induct [Pivot R] {P : GL2 R → Prop}
    (diag : ∀ z, P (diagA z)) (unip : ∀ x, P (upper x)) (s : P turn)
    (mul : ∀ g h, P g → P h → P (g*h))
    (g : GL2 R) : P g := by
  obtain ⟨z,t,u,y,x,rfl⟩ := pivot_factor g
  rw [lower_factor, ← diagA_mul_diagD, diagD_factor]
  repeat first | apply mul | exact s | apply diag | apply unip

end OAI.NumberTheory.RankCircuits.LT.GL
