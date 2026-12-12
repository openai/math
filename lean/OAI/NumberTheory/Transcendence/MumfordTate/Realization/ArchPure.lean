module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds

/-! # Smooth projective cohomology has pure weight -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate Groups

variable [Geo.Mixed]
  {k : Type} [Field k] {s : k →+* ℂ}
  {A : SchFT k} [Smooth A.π] [IsProjective A.π] {i : ℤ}
  {n : Type} [DecidableEq n] [Fintype n]

theorem Frames.arch_pureWeight [FrameMixed] (r : (single A).Frames s i n) (K) :
    (r.arch K).PureWeight id i := by
  apply RSys.pureWeight_of_W
  · rw [Frames.arch_W, Frames.W, projective_W_bot _ _ _ (by omega), Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
  · rw [Frames.arch_W, Frames.W, projective_W_top _ _ _ le_rfl, Submodule.comap_top]

theorem gsys_pureWeight [ArchTheory] (b : (single A).BBasis s i n) :
    ((single A).gsys s i b).PureWeight (hodgeGauge s) i := by
  let r := Frames.ofB b
  intro z
  rw [gsys_T]
  exact (r.gl_hodgeGauge _).trans (r.arch_pureWeight ⊤ z)

end OAI.NumberTheory.Transcendence.Cell
