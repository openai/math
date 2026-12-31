module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MGL.Maps

/-!
# Characters and unimodularity for adelic GL
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

variable {F : Type} [Field F] [NumberField F]

instance : CharactersDetermined (Adele F) where
  eq_of_scalar f g hf hg h a := by
    induction a using adelic_induction with
    | hs v a =>
      exact characters_eq_of_scalar (f.comp (single v)) (g.comp (single v)) (fun x ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, single_scalar, h]) a
    | hm a b ha hb => rw [map_mul, map_mul, ha, hb]
    | hc => exact isClosed_eq hf hg

end OAI.NumberTheory.Langlands.MGL
