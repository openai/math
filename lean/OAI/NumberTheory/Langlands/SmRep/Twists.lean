module

public import Mathlib.Algebra.Module.TransferInstance
public import OAI.NumberTheory.Langlands.SmRep.Constructions
public import OAI.Topology.Langlands.SmoothCharacter

/-!
# Character twists and conjugation
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

@[instance_reducible]
def twist (π : SmRep G) (χ : G →ₜ* ℂˣ) : SmRep G where
  V := π
  ρ :=
    { toFun := fun g => (χ g : ℂ) • π.ρ g
      map_one' := by simp
      map_mul' := by
        intro x y
        ext v
        simp [smul_smul]
        rw [mul_comm] }
  smooth x := by
    change ∀ᶠ g in 𝓝 1, (χ g : ℂ) • π.ρ g x = x
    filter_upwards [π.smooth x, eventually_eq_one_char χ] with g hx hg
    rw [hg, hx, Units.val_one, one_smul]

lemma twist_ρ (π : SmRep G) (χ : G →ₜ* ℂˣ) (g : G) (x : π) :
    (π.twist χ).ρ g x = (χ g : ℂ) • π.ρ g x := rfl

@[instance_reducible]
def char (χ : G →ₜ* ℂˣ) : SmRep G := (trivial G ℂ).twist χ

lemma char_ρ (χ : G →ₜ* ℂˣ) (g : G) (x : ℂ) :
    (char χ).ρ g x = (χ g : ℂ) * x := rfl

end

open scoped ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The conjugate vector space. -/
structure Bar (α : Type) where val : α

def Bar.equiv {α : Type} : Bar α ≃ α := ⟨Bar.val, Bar.mk, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Bar V) := Bar.equiv.addCommGroup

instance : Module ℂ (Bar V) :=
  letI : Module ℂ (Bar V) := Bar.equiv.addEquiv.module ℂ
  Module.compHom _ (starRingEnd ℂ)

@[instance_reducible]
def conjugate (π : SmRep G) : SmRep G where
  V := Bar π
  ρ :=
    { toFun := fun g =>
        { toFun := fun x => ⟨π.ρ g x.val⟩
          map_add' := fun _ _ => congrArg Bar.mk (map_add _ _ _)
          map_smul' := fun _ _ => congrArg Bar.mk (map_smul _ _ _) }
      map_one' := by ext x; exact congrArg Bar.mk (π.ρ_one _)
      map_mul' := by intro g h; ext x; exact congrArg Bar.mk (π.ρ_mul ..) }
  smooth x := (π.smooth x.val).mono fun _ h => congrArg Bar.mk h

def unbar (π : SmRep G) : π.conjugate ≃ₗ⋆[ℂ] π where
  __ := Bar.equiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unbar_ρ (π : SmRep G) (g : G) (x : π.conjugate) :
    π.unbar (π.conjugate.ρ g x) = π.ρ g (π.unbar x) := rfl

end OAI.NumberTheory.Langlands.SmRep
