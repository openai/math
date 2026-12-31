module

public import OAI.NumberTheory.Langlands.LMS.SceneAPI
public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.Arrows.Atlas

/-!
# Arithmetic atlas of a stage

Extension of the LMS scene bridge to all places, specialization and degree.
Total units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS

open Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
variable {I : Type} {n : I → ℝ}

structure Stage.AtlasBridge (U : Stage C n) (v : Rows.View C D) (T : Atlas n D) where
  gen : U.G.SceneBridge v T.gen
  loc (i) : (U.L i).SceneBridge v (T.loc i)
  pack_sun (i) {X A} (j : v.Frame X A) (x) :
    (loc i).pack j (U.R i x) = T.sun i (gen.pack j x)
  j_pack (i) {X A} (j : v.Frame X A) (x z) :
    (T.sun i).J (gen.pack j x) ((loc i).pack j z) = A.dim * (U.R i).J x z
  d_pack {X A} (j : v.Frame X A) (x) :
    T.d X (gen.pack j x) = ↑A.dim * U.ht.d x
  flat : T.Flat

class AtlasTheory : Prop where
  exists_bridge {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}} {I : Type} {n : I → ℝ}
    (U : Stage C n) (v : Rows.View C D) :
    ∃ T, Nonempty (U.AtlasBridge v T)

namespace Stage
variable [AtlasTheory] (U : Stage C n) (v : Rows.View C D)

def atlas : Atlas n D :=
  (AtlasTheory.exists_bridge U v).choose

def atlasBridge : U.AtlasBridge v (U.atlas v) :=
  Classical.choice (AtlasTheory.exists_bridge U v).choose_spec

theorem flat_atlas : (U.atlas v).Flat :=
  (U.atlasBridge v).flat

end Stage
end OAI.NumberTheory.Langlands.LMS
