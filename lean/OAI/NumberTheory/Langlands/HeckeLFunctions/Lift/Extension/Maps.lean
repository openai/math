module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.LiftExtension

/-!
# Maps of the lift exact sequence
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] (E : Extension X P) {Y : X.Test}

/-- First map of the exact sequence. -/
def i : E.A ⟶ E.C :=
  mkAppm (fun _ => {
    toFun x := ⟨((0,0), x.val), (mem_csub E).mpr ((mem_asub E).mp x.property)⟩
    map_add' _ _ := Subtype.ext (Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) rfl)
    map_smul' _ _ := Subtype.ext (Prod.ext (Prod.ext (smul_zero _).symm (smul_zero _).symm) rfl)
  }) fun _ _ f _ => Subtype.ext (Prod.ext (Prod.ext (map_zero (resm E.T f)) rfl) rfl)

/-- Second map of the exact sequence. -/
def π : E.C ⟶ E.B :=
  mkAppm (fun _ => {
    toFun x := ⟨x.val.1, (mem_bsub E).mpr (((mem_csub E).mp x.property).lifts)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }) fun _ _ _ _ => rfl

@[simp]
theorem i_val (x : VAt E.A Y) : (appm E.i Y x).val = ((0,0), x.val) := rfl

@[simp]
theorem π_val (x : VAt E.C Y) : (appm E.π Y x).val = x.val.1 := rfl

theorem i_injective (Y) : Function.Injective (appm E.i Y) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : VAt E.C Y => x.val.2) h)

theorem i_π_exact (x : VAt E.C Y) :
    appm E.π Y x = 0 ↔ x ∈ Set.range (appm E.i Y) := by
  constructor
  · rintro h
    have hx : x.val.1 = (0, 0) := congrArg (fun x : VAt E.B Y => x.val) h
    have h := E.mem_csub.mp x.property
    rw [hx] at h
    exact ⟨⟨_, E.mem_asub.mpr h⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩
  · rintro ⟨_, rfl⟩; rfl

theorem π_surjective (x : VAt E.B Y) :
    Locally Y fun _ f => resm E.B f x ∈ Set.range (appm E.π _) :=
  Locally.mono (E.mem_bsub.mp x.property) fun _ f ⟨d, hd⟩ =>
    ⟨⟨((resm E.B f x).val, d), E.mem_csub.mpr hd⟩, rfl⟩

/-- Inclusion of the kernel. -/
def i₀ : E.A ⟶ E.C₀ :=
  mkAppm (fun _ => {
    toFun x := ⟨(0, x.val), E.mem_c₀sub.mpr (E.mem_asub.mp x.property)⟩
    map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)
    map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl)
  }) fun _ _ f _ => Subtype.ext (Prod.ext (map_zero (resm E.T f)) rfl)

/-- Projection to tensors. -/
def π₀ : E.C₀ ⟶ E.T :=
  mkAppm (fun _ => {
    toFun x := x.val.1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }) fun _ _ _ _ => rfl

@[simp]
theorem i₀_val (x : VAt E.A Y) : (appm E.i₀ Y x).val = (0, x.val) := rfl

@[simp]
theorem π₀_val (x : VAt E.C₀ Y) : appm E.π₀ Y x = x.val.1 := rfl

theorem i₀_injective (Y) : Function.Injective (appm E.i₀ Y) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : VAt E.C₀ Y => x.val.2) h)

theorem i₀_π₀_exact (x : VAt E.C₀ Y) :
    appm E.π₀ Y x = 0 ↔ x ∈ Set.range (appm E.i₀ Y) := by
  rw [π₀_val]
  constructor
  · rintro hx
    have h := E.mem_c₀sub.mp x.property
    rw [hx] at h
    exact ⟨⟨_, E.mem_asub.mpr h⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩
  · rintro ⟨_, rfl⟩; rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
