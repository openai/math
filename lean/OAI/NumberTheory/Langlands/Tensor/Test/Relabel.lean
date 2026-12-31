module

public import OAI.NumberTheory.Langlands.Tensor.Test.Product

/-! # Relabel tests -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Test

variable {X Y Z K α : Type} [CommMonoidWithZero K]

/-- Change the site of each leg. -/
def relabel (f : X → Y) : Test X K →*₀ Test Y K where
  toFun := lift (fun A t => Test.mk (A.map f) t) (by
    intro _ _ _ _ _ _ _ _ g h
    exact pad g ⟨fun _ _ _ => by simp only [Format.map_eqAt, h.fmt], h.coeff, h.zero⟩)
  map_zero' := by
    change lift _ _ (Test.mk (α := Empty) .triv 0) = _
    rw [lift_mk, mk_zero]
  map_one' := by
    rw [one_def, one_def, lift_mk]
    exact congrArg (fun A => Test.mk A _) (Subsingleton.elim _ _)
  map_mul' x y := by
    induction x using ind
    induction y using ind
    rw [mk_mul, lift_mk, lift_mk, lift_mk, mk_mul]
    apply congrArg (fun A => Test.mk A _)
    ext
    simp [forall_and]

@[simp]
theorem relabel_mk [Finite α] (f : X → Y) (A : Format X α) (t : α → K) :
    relabel f (Test.mk A t) = Test.mk (A.map f) t :=
  lift_mk ..

@[simp]
theorem relabel_id (x : Test X K) : relabel id x = x := by
  induction x using ind
  rw [relabel_mk]
  apply congrArg (fun A => Test.mk A _)
  ext
  simp

theorem relabel_relabel (f : X → Y) (g : Y → Z) (x : Test X K) :
    relabel g (relabel f x) = relabel (g ∘ f) x := by
  induction x using ind
  rw [relabel_mk, relabel_mk, relabel_mk]
  apply congrArg (fun A => Test.mk A _)
  ext
  simp only [Format.map_eqAt, Function.comp_apply]
  exact ⟨fun h i hi => h (f i) hi i rfl, fun h j hj i hi => h i (by rw [hi, hj])⟩

@[simp]
theorem relabel_eq_zero (f : X → Y) (x : Test X K) : relabel f x = 0 ↔ x = 0 := by
  induction x using ind
  simp

end OAI.NumberTheory.Langlands.Tensor.Test
