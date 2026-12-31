module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pola.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

/-!
# Clock seam to `Pola.bill`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pola

set_option autoImplicit false

section
variable {n : ℕ} {E Leg : Type} (A : Arrangement n E Leg) (x : A.clock.Jump → ℝ)

/-- Select the early and late entries. -/
def early (j : A.profile.Panel) := x (A.clock.onset (A.panelEquiv j))
def late (j : A.profile.Panel) :=
  x ⟨A.panelEquiv j, (A.clock.onsetIdx (A.panelEquiv j)).rev⟩

lemma wallWidth : A.wallWidth x = merge A.profile (early A x) (late A x) := by
  funext j
  cases j <;> rfl
end

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} (a : S.QuakeShape) (s : Bool)

lemma dial (t : S.clock.Color) (v : S.clock.Variant) :
    (S.dial t v).color = S.clock.variantColor t v := by
  simp only [FieldSetup.dial]; split <;> rfl

/-- Selected clocks on the actual dial. -/
lemma select (d : S.Dial) :
    (∀ j,
      early (a.arr s) d.color (.inl j) = d.t₁ ((a.arr s).legEquiv j) ∧
      late (a.arr s) d.color (.inl j) = d.t₃ ((a.arr s).legEquiv j)) ∧
    (∀ j,
      early (a.arr s) d.color (.inr j) = d.a₁ j ∧
      late (a.arr s) d.color (.inr j) = d.a₂ j) :=
  ⟨fun _ ↦ ⟨rfl,rfl⟩, fun _ ↦ ⟨rfl,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pola
