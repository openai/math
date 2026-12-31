module

public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.UpperRam

/-!
# Upper filtration on the local Weil group
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil
open UpperRam

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

instance : UpperRam (LocalWeil K) where
  ram r := (AbsGal.upper K r).comap (toGalois K).toMonoidHom
  normal r := Subgroup.normal_comap _
  closed r := (AbsGal.upper_isClosed K r).preimage (toGalois K).continuous
  antitone _ _ h := Subgroup.comap_mono (AbsGal.upper_antitone K h)
  ram_of_nonpos r h := by
    rw [AbsGal.upper_of_nonpos K h]
    exact Subgroup.ext fun w => (mem_inertia w).symm
  iInf_eq_bot := by
    rw [← Subgroup.comap_iInf, AbsGal.iInf_upper]
    refine le_bot_iff.mp fun x hx => ?_
    have : toGalois K x = 1 := hx
    exact injective_toGalois K (this.trans (map_one _).symm)

lemma ram_eq (r : ℝ) :
    ram r = (AbsGal.upper K r).comap (toGalois K).toMonoidHom := rfl

lemma mem_ram (r : ℝ) (w : LocalWeil K) :
    w ∈ ram r ↔ toGalois K w ∈ AbsGal.upper K r := Iff.rfl

lemma iInf_lt_ram (r : ℝ) :
    ⨅ s < r, ram s = ram (W := LocalWeil K) r := by
  simp_rw [ram_eq, ← Subgroup.comap_iInf, AbsGal.iInf_lt_upper]

lemma map_ram (r : ℝ) :
    (ram r).map (toGalois K).toMonoidHom = AbsGal.upper K r := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr le_rfl) ?_
  intro σ hσ
  have h : AbsGal.degree K σ = 1 := AbsGal.upper_le_inertia K r hσ
  obtain ⟨w,rfl,-⟩ := exists_lift_na σ 0 (by simp [h])
  exact ⟨w,hσ,rfl⟩

end LocalWeil
end OAI.NumberTheory.Langlands
