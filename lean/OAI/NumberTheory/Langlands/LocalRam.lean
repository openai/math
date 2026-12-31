module

public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.Square
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.RamExtension

import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Further upper ramification compatibility
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

namespace Prolong
open UpperRam

variable {v : FinPlace F} (P : Prolong K ι v) [FullLocalRam K]

theorem map_ram_proj (r : ℝ) :
    (ram r).map P.proj.toMonoidHom = ram r := by
  rw [LocalWeil.ram_eq v.Comp, ← FullLocalRam.proj P]
  change _ = ((ram r).map
    ((LocalWeil.toGalois _).toMonoidHom.comp P.proj.toMonoidHom)).comap _
  rw [← Subgroup.map_map, Subgroup.comap_map_eq_self_of_injective]
  exact LocalWeil.injective_toGalois _

theorem comap_ram_proj [GenuineWeil K] (r : ℝ) :
    (ram r).comap P.proj.toMonoidHom = ram r := by
  rw [← P.map_ram_proj, Subgroup.comap_map_eq_self_of_injective]
  exact P.proj_injective

end Prolong

namespace LocalArc

open Analysis.Langlands Langlands

variable {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)
  [FullLocalBasic K] [FullLocalMoveFinite K]

theorem extension_of_ram [Ram.ExtensionLaws]
    (hp : ∀ r, (UpperRam.ram r).map ((LocalWeil.toGalois _).comp P.proj).toMonoidHom =
      AbsGal.upper v.Comp r)
    (hb : ∀ r, (UpperRam.ram r).comap b.mapW.toMonoidHom =
      UpperRam.ram (Ram.psi v.Comp w.Comp r)) :
    UpperRam.Extension b.mapW (Ram.psi v.Comp w.Comp)
      (ramIndex v.Comp w.Comp) (diffExp v.Comp w.Comp) := by
  refine Ram.extension_of_range b.g b.continuous _ _ hp ?_ b.mapW_isOpenEmbedding
    b.compatible_mapW b.compatible_mapW_d b.index_mapW hb
  rw [b.range_mapW, LocalWeil.range_map, Subgroup.comap_comap]
  rfl

theorem absDegree_eq :
    absDegree w.Comp =
      ramIndex v.Comp w.Comp * b.compatible_mapW.d * absDegree v.Comp := by
  let := normedAlgebraOfIsometry b.g.base (b.g.base.isometry_of_continuous_local b.continuous)
  rw [b.compatible_mapW_d, ramIndex_mul_resDegree, mul_comm, absDegree_mul_finrank]

end LocalArc
end OAI.NumberTheory.Langlands
