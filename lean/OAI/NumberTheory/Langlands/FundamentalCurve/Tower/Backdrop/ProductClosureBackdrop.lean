module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductBackdrop
import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMapAPI.AtlasMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure

/-!
# Backdrop glue
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open scoped Ac

theorem Tower.Backdrop.proved : Tower.Backdrop := by
  exact @Tower.Backdrop.mk TowerPersistenceAPI.proved LevelSourceAPI.proved KernelAPI.proved
    Arith.HaveTiltTrick.proved AtlasMapAPI.proved HaveAtlas.proved WallsAPI.proved haveSC

end OAI.NumberTheory.Langlands.FundamentalCurve
