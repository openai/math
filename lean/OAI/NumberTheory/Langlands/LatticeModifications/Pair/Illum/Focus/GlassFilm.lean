module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing

/-! Enhancing the film comparison of Seeing through Gears of Camera. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus

open Emission Supply PIT Probe DG

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable [CanvasLaw] [Gear.Gels]
variable (g : Focus O) {σ : Type} [Fintype σ] {n : σ → ℕ}
variable {s : Lab.Stencil σ O.ι} (p : O.fol.studio.test.Pencil n s)

-- Definitional composites
set_option backward.isDefEq.lazyProjDelta false

/-- The isomorphism used for `glass` has an enhanced representative. -/
theorem gelFilm (l : Line ℚ n) :
    (g.gaze (p.f.obj l)).Gel
      ((Gear.ofMap g.gauge.look).seq (Gear.strip (p.light g.gauge.ink.metal) l))
      (g.film p l) :=
  (Gear.Gels.light_iso p g.gauge.ink.metal l).symm.pre (Gear.ofMap g.gauge.look)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
