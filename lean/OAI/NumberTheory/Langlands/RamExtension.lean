module

public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Extensions of upper-filtered Weil groups
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  (g : ClosureHom K L) (hg : Continuous g.base)

namespace Ram

open Analysis.Langlands Langlands
open Topology Langlands.WeilDegree

include hg in
theorem extension_of_range [ExtensionLaws]
    {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
    {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']
    (f : W' →ₜ* W) (p : W →* AbsGal K)
    (hp : ∀ r, (UpperRam.ram r).map p = AbsGal.upper K r)
    (hr : f.toMonoidHom.range = g.galMap.toMonoidHom.range.comap p)
    (ho : IsOpenEmbedding f)
    (hc : Compatible f.toMonoidHom)
    (hd : hc.d = resDegree K L)
    (hi : f.toMonoidHom.range.index = g.base.degree)
    (hm : ∀ r, (UpperRam.ram r).comap f.toMonoidHom = UpperRam.ram (psi K L r)) :
    UpperRam.Extension f (psi K L) (ramIndex K L) (diffExp K L) := by
  let := normedAlgebraOfIsometry g.base (g.base.isometry_of_continuous_local hg)
  have he := ExtensionLaws.law g hg
  have heq r : UpperRam.ramIndex f r = extensionIndex g r := by
    rw [UpperRam.ramIndex, hr, Subgroup.relIndex_comap, hp, extensionIndex]
  refine ⟨ho, hc, psi_zero .., hm, (heq 0).trans he.zero, ?_, ramIndex_pos .., ?_, ?_⟩
  · rw [hd, hi, ramIndex_mul_resDegree]
    rfl
  · simp only [heq]
    exact he.map
  · simp only [heq]
    exact he.different

end Ram

namespace LocalWeil

theorem extension_map [Ram.ExtensionLaws] :
    UpperRam.Extension (map g hg) (Ram.psi K L) (ramIndex K L) (diffExp K L) := by
  refine Ram.extension_of_range g hg _ _ (map_ram _) (range_map g hg) (isOpenEmbedding_map g hg)
    (compatible_map g hg) (compatible_map_d g hg) (index_map g hg) (fun r => ?_)
  ext w
  rw [Subgroup.mem_comap, mem_ram, mem_ram]
  change toGalois K (map g hg w) ∈ _ ↔ _
  rw [toGalois_map, ← (Ram.ExtensionLaws.law g hg).comap]
  rfl

end LocalWeil
end OAI.NumberTheory.Langlands
