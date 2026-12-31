module

public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
public import OAI.NumberTheory.Langlands.SmRep.Admissible
public import OAI.NumberTheory.Langlands.SmRep.ExactOp

/-!
# More properties of character twists
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {π : SmRep G} (χ : G →ₜ* ℂˣ)

lemma exactOp_twist : ExactOp (fun π => π.twist χ) where
  zero h := h
  ses e := .inl (e.twist χ).extension

lemma fixed_twist_eq (π : SmRep G) {S : Set G} (h : ∀ g ∈ S, χ g = 1) :
    (π.twist χ).fixed S = π.fixed S := by
  ext x
  simp +contextual only [mem_fixed, twist_ρ, h, Units.val_one, one_smul]

lemma Admissible.twist (h : π.Admissible) : (π.twist χ).Admissible := by
  apply Admissible.of_basis
  intro S hS
  refine ⟨S ∩ {g | χ g = 1}, Set.inter_subset_left, ?_⟩
  rw [fixed_twist_eq χ π (fun _ hx => hx.2)]
  exact h.fixed (inter_mem hS (eventually_eq_one_char χ))

lemma admissible_twist_iff : (π.twist χ).Admissible ↔ π.Admissible :=
  ⟨fun h => by rw [← twist_twist_inv π χ]; exact h.twist _, .twist χ⟩

lemma admissible_char : (char χ).Admissible :=
  @Admissible.of_finite _ _ _ (char χ) (inferInstanceAs (FiniteDimensional ℂ ℂ))

lemma irred_char : (char χ).Irred := (irred_trivial G).twist χ

def charHom (x : π) (hx : ∀ g, π.ρ g x = (χ g : ℂ) • x) : (char χ).Hom π where
  toLinearMap := LinearMap.toSpanSingleton ℂ π x
  comm' g c := by
    change ℂ at c
    change ((χ g : ℂ) * c) • x = π.ρ g (c • x)
    rw [map_smul, hx, smul_smul, mul_comm]

lemma charHom_apply (x : π) (h) (z : ℂ) : charHom χ x h z = z • x := rfl

lemma Irred.isIso_char (h : π.Irred) {x : π}
    (hx : ∀ g, π.ρ g x = (χ g : ℂ) • x) (hne : x ≠ 0) : π.IsIso (char χ) := by
  refine ((irred_char χ).isIso h (f := charHom χ x hx) ?_).symm
  intro e
  apply hne
  rw [← one_smul ℂ x, ← charHom_apply χ x hx, e]
  rfl

lemma isIso_char_iff (χ' : G →ₜ* ℂˣ) : (char χ).IsIso (char χ') ↔ χ = χ' := by
  constructor
  · rintro ⟨e⟩
    ext g
    have h : (e (1 : ℂ) : ℂ) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (one_ne_zero (α := ℂ))
    apply mul_right_cancel₀ (a := (χ g : ℂ)) h
    exact (map_smul e (χ g : ℂ) (1 : ℂ)).symm.trans (e.comm g _)
  · rintro rfl; rfl

end OAI.NumberTheory.Langlands.SmRep
