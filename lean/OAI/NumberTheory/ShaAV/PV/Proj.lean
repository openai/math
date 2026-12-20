module
public import OAI.NumberTheory.ShaAV.PV.Morphisms

/-! # Projective space -/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace SAV.PV

/-- Projective space on coordinates `ι`. -/
abbrev proj (ι : Type) [Fintype ι] [LinearOrder ι] : PV where
  pts := {u : ι → ℂ // Normalized u}
  ι := ι
  coord := Subtype.val
  coord_injective := Subtype.val_injective
  normalized u := u.2
  cut hu _ := ⟨⟨_,hu⟩,rfl⟩

/-- Affine coordinate of the projective line. -/
def affine (t : ℂ) : proj (Fin 2) :=
  ⟨fun i => if i = 0 then 1 else t,0,rfl,fun _ hj => (not_lt_bot hj).elim⟩

@[simp] theorem coord_affine_zero (t : ℂ) : (proj (Fin 2)).coord (affine t) 0 = 1 := rfl

@[simp] theorem coord_affine_one (t : ℂ) : (proj (Fin 2)).coord (affine t) 1 = t := rfl

theorem affine_injective : Function.Injective affine :=
  fun _ _ h => congrArg ((proj (Fin 2)).var 1) h

/-- The point at infinity. -/
def infinity : proj (Fin 2) :=
  ⟨fun i => if i = 0 then 0 else 1,1,rfl,fun j hj => if_pos (by omega)⟩

@[simp] theorem coord_infinity_zero : (proj (Fin 2)).coord infinity 0 = 0 := rfl
@[simp] theorem coord_infinity_one : (proj (Fin 2)).coord infinity 1 = 1 := rfl

theorem affine_ne_infinity (t : ℂ) : affine t ≠ infinity :=
  fun h => one_ne_zero (α := ℂ) (congrArg ((proj (Fin 2)).var 0) h)

/-- Scalar regular functions as maps to the projective line. -/
theorem reg_affine (X : PV) {f : X → ℂ} :
    X.Reg (proj (Fin 2)) (fun x => affine (f x)) ↔ ∀ x, X.RegAt x f := by
  constructor
  · intro h x
    obtain ⟨d,g,hx,hg⟩ := h x
    refine ⟨d,g,?_,hx,hg 1⟩
    simpa using show g * 1 ∈ X.forms d from hg 0
  · intro h x
    obtain ⟨d,g,hg,hx,hf⟩ := h x
    refine ⟨d,g,hx,?_⟩
    intro i
    change Fin 2 at i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change g * 1 ∈ _
      rwa [mul_one]
    · exact hf

end SAV.PV
