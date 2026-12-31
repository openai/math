module

public import OAI.NumberTheory.Langlands.SmRep.InductionDefs
import OAI.NumberTheory.Langlands.SmRep.FG

/-!
# Realizing open-subgroup characters
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open SmRep

open Filter Topology

/-- A smooth character on an open subgroup occurs in some irrep.
We allow parametrization of the subgroup through an auxiliary group. -/
lemma realize
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    (α : H →* G) (β : H →* ℂˣ) (h : ∀ x, α x = 1 → β x = 1)
    (hy : ∀ᶠ g in 𝓝 (1 : G), ∃ x, α x = g ∧ β x = 1) :
    ∃ (π : SmRep G) (v : π), π.Irred ∧ v ≠ 0 ∧ ∀ x, π.ρ (α x) v = (β x : ℂ) • v := by
  classical
  let f (g : G) : ℂ := if e : ∃ x, α x = g then β e.choose else 0
  have fgood (x : H) : f (α x) = β x := by
    have e : ∃ y, α y = α x := ⟨_, rfl⟩
    have z := h (e.choose * x⁻¹) (by rw [map_mul, map_inv, e.choose_spec, mul_inv_cancel])
    rw [map_mul, map_inv, mul_inv_eq_one] at z
    simp [f,e,z]
  have eigen (x : H) : translation G ℂ (α x) f = (β x : ℂ) • f := by
    funext g
    change f (g * α x) = (β x : ℂ) * f g
    by_cases e : ∃ y, α y = g
    · obtain ⟨y,rfl⟩ := e
      rw [← map_mul, fgood, fgood, map_mul, Units.val_mul, mul_comm]
    · have e' : ¬∃ y, α y = g * α x := by
        rintro ⟨y,hy⟩
        exact e ⟨y * x⁻¹, by rw [map_mul, map_inv, hy, mul_inv_cancel_right]⟩
      simp [f,e,e']
  let v : smoothFunctions G ℂ := ⟨f, by
    filter_upwards [hy] with g hg
    obtain ⟨x,rfl,hx⟩ := hg
    rw [eigen, hx, Units.val_one, one_smul]⟩
  have hv : v ≠ 0 := by
    intro e
    have k := congrFun (congrArg Subtype.val e) (α 1)
    change f _ = 0 at k
    rw [fgood, map_one, Units.val_one] at k
    exact one_ne_zero k
  obtain ⟨S,y,π,p,_,ey,hπ,_,hne⟩ := exists_irred_quot_span hv
  refine ⟨π,p y,hπ,hne,fun x => ?_⟩
  rw [← p.comm, ← map_smul]
  congr 1
  apply (show Function.Injective S.incl from fun _ _ => Subtype.ext)
  rw [S.incl.comm, map_smul, ey]
  exact Subtype.ext (eigen x)

end OAI.RepresentationTheory.Langlands.SCusp
