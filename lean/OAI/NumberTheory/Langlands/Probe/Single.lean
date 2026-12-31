module

public import OAI.NumberTheory.Langlands.Probe.Koszul

/-!
# Single-axis notation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

/-- Dimensions for one axis. -/
abbrev one (d : ℕ) : Unit → ℕ := fun _ => d

/-- Level for one axis. -/
def pt {G : Type} (x : G) : Unit → G := fun _ => x

variable {G : Type}

@[simp] theorem pt_apply (x : G) (i) : pt x i = x := rfl
@[simp] theorem pt_eta (x : Unit → G) : pt (x ()) = x := rfl

theorem pt_injective : Function.Injective (pt (G := G)) :=
  fun _ _ e => congrFun e ()

@[simp] theorem pt_le_pt [LE G] {x y : G} : pt x ≤ pt y ↔ x ≤ y :=
  ⟨fun h => h (), fun h _ => h⟩

@[simp] theorem axis_unit [AddCommGroup G] (x : G) : axis () x = pt x :=
  funext fun () => axis_here () x

/-- Single-axis object. -/
abbrev ln (d : ℕ) (x : G) : Line G (one d) := bundle _ (pt x)

end OAI.NumberTheory.Langlands.Probe
