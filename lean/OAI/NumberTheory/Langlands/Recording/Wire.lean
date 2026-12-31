module

public import OAI.NumberTheory.Langlands.ArrayScore
public import OAI.NumberTheory.Langlands.Normalized

/-!
# Sector-wise permutation gates

For SP §7.1, P2 probes:permutations and P4 readings:permutations.
Definitions on arbitrary biproduct sectors; mechanics of recording on these
inputs in other files under `Recording`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

variable {I J S : Type*}

/-- Send bit i to location π i. -/
def bit (π : Perm I) : Perm (I → Bool) :=
  Equiv.arrowCongr π (Equiv.refl Bool)

@[simp] theorem bit_apply_apply (π : Perm I) (a : I → Bool) (i : I) :
    bit π a i = a (π.symm i) := rfl

@[simp] theorem bit_symm_apply_apply (π : Perm I) (a : I → Bool) (i : I) :
    (bit π).symm a i = a (π i) := rfl

theorem bit_mul (π π' : Perm I) : bit (π * π') = bit π * bit π' :=
  Equiv.ext (fun _ => rfl)

theorem bit_inv (π : Perm I) : bit π⁻¹ = (bit π)⁻¹ :=
  Equiv.ext (fun _ => rfl)


variable {C : Ac} [Finite J] [Finite S] (X : S → C)

/-- Projector onto matching sectors with π(i)=j. -/
def event (p : S → Perm I) (i j : I) : Mor (bipro X) (bipro X) := by
  classical
  exact bipro.map fun s => if p s i = j then aid (X s) else 0

/-- Permute repeat index by sector. -/
def wire (g : S → Perm J) : IsoA (copies J (bipro X)) (copies J (bipro X)) :=
  (copies.mix J X).symm.trans ((bipro.iso (fun s => copies.reindex (X s) (g s))).trans
    (copies.mix J X))

variable [Abel C]

section

variable [Measured C] [LengthComplete C] {X} (F : Score (Sb (bipro X)))

/-- Matching projector filtration loss L. -/
def EventLoss (p : S → Perm I) (L : ℝ) : Prop :=
  ∀ i j t, (event X p i j).Sends (F.ge (t + L)) (F.ge t)

/-- Normalized displacement. -/
def wireCost (g : S → Perm J) : ℝ :=
  (F.diag J).nd2 ((wire X g).score (F.diag J))

def bitCost [Finite I] (p : S → Perm I) : ℝ :=
  wireCost F (fun s => bit (p s))

end

theorem proj_event [DecidableEq I] (p : S → Perm I) (i j : I) (x : El (bipro X)) (s : S) :
    proj X s (event X p i j x) = if p s i = j then proj X s x else 0 := by
  by_cases h : p s i = j <;> simp [event, h]

variable (g : S → Perm J)

theorem wire_hom_tuple (x : J → ∀ s, El (X s)) :
    (wire X g).hom (tuple fun j => tuple (x j)) =
      tuple (fun j => tuple fun s => x ((g s).symm j) s) := by
  simp [wire]

@[simp] theorem proj_wire_hom (x : El (copies J (bipro X))) (j : J) (s : S) :
    proj X s (proj (fun _ => bipro X) j ((wire X g).hom x)) =
      proj X s (proj (fun _ => bipro X) ((g s).symm j) x) := by
  let y : J → ∀ s, El (X s) := fun j s => proj X s (proj (fun _ => bipro X) j x)
  have : tuple (fun j => tuple (y j)) = x := by simp [y]
  rw [← this, wire_hom_tuple, proj_tuple, proj_tuple, proj_tuple, proj_tuple]

theorem wire_hom_proj (j : J) (s : S) :
    (wire X g).hom ≫ₐ proj (fun _ => bipro X) j ≫ₐ proj X s =
      proj (fun _ => bipro X) ((g s).symm j) ≫ₐ proj X s :=
  Mor.ext fun x => by simp

theorem wire_mul (g' : S → Perm J) :
    wire X (fun s => g s * g' s) = (wire X g').trans (wire X g) := by
  exact IsoA.ext (Mor.ext fun _ => el_ext fun _ => el_ext fun _ => by simp; rfl)

@[simp] theorem proj_wire_inv (x : El (copies J (bipro X))) (j : J) (s : S) :
    proj X s (proj (fun _ => bipro X) j ((wire X g).inv x)) =
      proj X s (proj (fun _ => bipro X) (g s j) x) := by
  simpa using (proj_wire_hom X g ((wire X g).inv x) (g s j) s).symm

theorem wire_inv : wire X (fun s => (g s)⁻¹) = (wire X g).symm :=
  IsoA.ext (Mor.ext fun _ => el_ext fun _ => el_ext fun _ => by simp; rfl)

theorem wire_entry (u v : J) :
    entry (wire X g).hom u v = event X g v u := by
  classical
  apply Mor.ext
  intro x
  rw [entry_apply]
  apply el_ext
  intro s
  rw [proj_wire_hom, proj_event]
  by_cases h : g s v = u
  · subst u; simp
  · rw [ite_eq_right h, proj_incl_apply_ne, Mor.map_zero]
    exact fun he => h (by rw [← he]; simp)

end OAI.NumberTheory.Langlands.Recording
