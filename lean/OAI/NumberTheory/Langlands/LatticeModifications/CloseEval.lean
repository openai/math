module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Muffs
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Dual
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Unified
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseGuys
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure

/-! # Eval: licence supplement -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  ZenithLaw.proved haveCastLaw haveCanvasLaw FullTest.paintLaw

open Supply Licence

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

namespace Emission.Years

/-- The domestic Look is genuine licensed evaluation.
Sightlines (positive identification frames) exist. -/
def Eval (x : Years K T) (U : UFrame I) (s : ℕ → ℕ) (F : Face) (m : T.Records) :=
  ∀ (c : Seal.Mode) (Y : Mint (x.contents U)), Y.Good 1 →
    let B := (x.stage U).bill F m
    let V := x.venue U c F m
    Nonempty (B.studio.Sightline F.cone c Y) ∧
      ∃ w : Watch (F.degrees s) Y.metal (B.roll.post Y.up) V.P.price ((x.scene U F m).gen c),
        w.view = B.studio.look Y F.cone c

variable {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

theorem Vetted.eval (h : x.Vetted U s F m) : x.Eval U s F m := by
  intro c _ y
  have v := h.production.valid
  obtain ⟨x⟩ := v.sightline c y
  exact ⟨⟨x⟩,v.watch _ y x,rfl⟩


theorem Age.eval {p d} (h : x.Age U p s d F m) : x.Eval U s F m := by
  intro c _ y
  have v := (ZenithLaw.polished h).toProduction.valid
  obtain ⟨x⟩ := v.sightline c y
  exact ⟨⟨x⟩,v.watch _ y x,rfl⟩

end Emission.Years

theorem Bonus.Port.embroidered (P : Bonus.Port K T) {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.Embroidered s := by
  exact embroider h

theorem Bonus.Port.united (P : Bonus.Port K T) {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.United s := by
  have := FullTest.GuysLaw.proved
  exact unified h

theorem Bonus.Port.unity (P : Bonus.Port K T) {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.Unity s := by
  exact (P.united h).unity

theorem Bonus.Port.muffs (P : Bonus.Port K T) {p s d}
    (h : P.x.Age P.U p s d P.F P.m) : P.Muffs s := by
  exact makeMuffs (ZenithLaw.polished h).toProduction.valid h.hedge_basic.coherent
    (fun _ => FullTest.PaintLaw.armed P h)

end OAI.NumberTheory.Langlands.LatticeModifications
