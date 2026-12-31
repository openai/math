module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cabin.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.KImage

/-! Earned edges give square maps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]
variable {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

namespace Chest

variable {x : Chest A d a} {y : Chest A d b} {f : Tape B a b}
variable (lx : x.Live) (ly : y.Live) (e : x.Earns y f)

include lx ly e

lemma earned_base :
    (wireMap U p f).push x.cabin.top ≤ y.cabin.top := by
  rw [lx.stable.high, ly.stable.high]
  exact e false

lemma earned_square :
    lx.good.sq.Square ly.good.sq (wireMap U p f) ((lamp U p).map (x.map y f)) :=
  lx.good.square ly.good (f.map p) (e false) (e true)

variable {u : Mor x.prism.X y.prism.X}

lemma earned_K0 (echo : Cabin.Echo x.cabin y.cabin (wireMap U p f) u)
    (j : ℚ) (m : A)
    (h : u.push (d.get (x.prism.film.ker j d.W m)) ≤ d.get (y.prism.film.ker j d.W m)) :
    (x.map y f).push (x.K0 j m) ≤ y.K0 j m := by
  apply (light_sat U (bulbs p)).faithful.sub_le_sub.mp
  rw [(light_sat U (bulbs p)).exact.sub_push]
  rw [x.K0_image lx.good, y.K0_image ly.good]
  have sends := y.cabin.icon.push_mono h
  rw [echo.push] at sends
  intro z hz
  obtain ⟨s, hs, rfl⟩ := Mor.mem_push.mp hz
  obtain ⟨r,hr,k⟩ := lx.good.sq.mem_push.mp hs
  exact ly.good.sq.mem_push.mpr ⟨_, sends (Mor.mem_push.mpr ⟨r,hr,rfl⟩),
    earned_square lx ly e k⟩

end Chest
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
