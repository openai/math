module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle

/-! # Corresponding calibrated rulers at zero yaw -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

structure Stereoscope (d : σ → ℕ) where
  ruler : Ruler (x.machine m) Idle (Line ℚ d)
  tag : Line ℚ d → Entry I ℚ
  width (i) : (tag i).width = (ruler.tag i).width
  zero (i) : (tag i).yaw = 0
  s : Stencil σ F
  s' : Stencil σ (Option F)
  route (w) : s'.route w = railPath F (s.route w)
  enters : s.route.Enters (orthant σ) F.cone
  covers : s.Covers F.cone
  cal : ruler.Calibrated (bare x U F m).edict s
  cal' : (Ruler.mk ruler.reel tag).Calibrated (t.bill U F a m).edict s'

namespace Stereoscope

variable {t U F a m} (k : Stereoscope t U F a m d)

abbrev paid := Ruler.mk k.ruler.reel k.tag

abbrev point := k.cal.pencil.f.obj
abbrev point' := k.cal'.pencil.f.obj

/-- Also the bare stamped batch. -/
abbrev slot (w : (x.scene U F m).seed.Obj) (i) :=
  (t.bill U F a m).plate ((t.entrance U F a m).obj w) (k.point' i).val


end Stereoscope

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
