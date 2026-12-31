module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.Slice

/-! Windows for conjugated local Frobenius. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter Topology

variable [HasLoc K] [Stabilizers K] [LocPlaced K] [PrimeDistribution K]

theorem hits
    {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    {U : Set (ZF K ι)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᶠ t : ℝ in atTop, ∃ v ∈ S, ∃ g,
      (Multiplicative.ofAdd (-t), 1) * (g * aFrob K ι v * g⁻¹) ∈ U := by
  obtain ⟨z, hz⟩ := hne
  let p : KF K ι × ZF K ι → ZF K ι := fun x ↦ (1, x.1) * x.2
  have hp : IsOpen (p ⁻¹' U) := ho.preimage (by unfold p; fun_prop)
  have hm : (1, z) ∈ p ⁻¹' U := show 1 * z ∈ U by rwa [one_mul]
  obtain ⟨V, W, hV, hW, h1, hw, h⟩ := isOpen_prod_iff.mp hp _ _ hm
  have hs : {v | goodAt K ι v V} ∈ degreeOne F :=
    degreeOne_le_cofinite (PrimeDistribution.small ι (hV.mem_nhds h1))
  filter_upwards [PrimeDistribution.hits ι hW ⟨z, hw⟩ (inter_mem hS hs)]
  rintro t ⟨v, ⟨hv, hg⟩, y, hy, hty⟩
  change goodAt K ι v V at hg
  obtain ⟨k, e, he, eq⟩ := hg.conjugate (LocPlaced.aFrob_mem ι v) hy
  refine ⟨v, hv, (1, k), ?_⟩
  let a : ZF K ι := (Multiplicative.ofAdd (-t), 1)
  have swap : a * (1, e) = (1, e) * a := by simp [a]
  rw [eq, ← mul_assoc, swap, mul_assoc]
  exact @h (e, a * y) ⟨he, hty⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
