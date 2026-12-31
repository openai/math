module

public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Comparing a subadditive cost to the mass
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory

namespace TriCat

variable {C D : TriCat.{0}} {P : Price C} {φ : C → ℝ} {c : ℝ}

/-- The triangle properties of a fee; even positivity follows. -/
structure Tariff (C : TriCat.{0}) (φ : C → ℝ) : Prop where
  susp ⦃X Y⦄ : C.susp X Y → φ Y = φ X
  ext ⦃X Y Z⦄ : C.ext X Y Z → φ Y ≤ φ X + φ Z

lemma _root_.OAI.NumberTheory.Langlands.Price.Fee.tariff (h : P.Fee φ) : C.Tariff φ :=
  ⟨h.susp, h.ext⟩

namespace Tariff

variable (h : C.Tariff φ) {X Y Z : C}

include h

lemma map {F : D ⥤ C} (t : Exact F) : D.Tariff (φ ∘ F.obj) where
  susp _ _ s := h.susp (s.map t)
  ext _ _ _ e := h.ext (e.map t)

lemma iso (e : X ≅ Y) : φ X = φ Y := by
  obtain ⟨_, s⟩ := C.exists_susp X
  rw [← h.susp s, h.susp (s.of_iso e (.refl _))]

lemma right (t : C.ext X Y Z) : φ Z ≤ φ Y + φ X := by
  obtain ⟨_, s⟩ := C.exists_susp X
  rw [← h.susp s]
  exact h.ext (t.rot s)

open scoped ZeroObject in
lemma nonneg (X) : 0 ≤ φ X := by
  have : 0 ≤ φ 0 := by
    obtain ⟨_, s⟩ := C.exists_susp 0
    linarith [h.right s.ext, h.susp s]
  obtain ⟨_, s⟩ := C.exists_susp X
  linarith [h.ext s.ext, h.susp s]

lemma bound (p : ℝ) (base : ∀ X : P.heart p, φ X.1 ≤ c * P.mass X.1) :
    ∀ X, φ X ≤ c * P.mass X := by
  refine P.heart_induction p base ?_ ?_
  · intro X Y s
    rw [h.susp s, P.mass_susp s]
  · intro q X Y Z t i j
    rw [P.mass_split t, mul_add]
    exact (h.ext t.ext).trans (add_le_add i j)

lemma cut_eq {p : ℝ} (b : ∀ X, φ X ≤ c * P.mass X)
    (t : P.IsCut p X Y Z) (e : φ Y = c * P.mass Y) :
    φ X = c * P.mass X ∧ φ Z = c * P.mass Z := by
  rw [P.mass_split t, mul_add] at e
  have l := h.ext t.ext
  constructor
  · exact le_antisymm (b X) (by linarith [b Z])
  · exact le_antisymm (b Z) (by linarith [b X])

lemma piece_eq (b : ∀ X, φ X ≤ c * P.mass X) (e : φ X = c * P.mass X) (p q : ℝ) :
    φ (P.piece p q X) = c * P.mass (P.piece p q X) :=
  (h.cut_eq b (P.cut q _) (h.cut_eq b (P.cut p _) e).1).2

end Tariff
end TriCat
end OAI.NumberTheory.Langlands
