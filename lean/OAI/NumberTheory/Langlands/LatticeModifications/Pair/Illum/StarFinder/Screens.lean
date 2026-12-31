module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PaidFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain

/-! # Reading a star finder on a pencil -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Probe Supply
namespace StarFinder

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "O" => f.bare U F m c
local notation "S" => Objective.fol (f.bare U F m c)

variable (b : StarFinder f U F m c)
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [RoofLaw]
variable {s : Lab.Stencil σ (f.bare U F m c).ι}
variable (p : (f.bare U F m c).fol.studio.test.Pencil d s)

abbrev coin := b.focus.gauge.Y
abbrev flashLight := (S).studio.lamp (O).L c b.coin p

def reelFrame : Light.Frame (flashLight b p) (((S).studio.film p).post b.coin.up) (O).gen :=
  Studio.Sightline.frame b.ready.chart p

def capture (t) :
    AI (paidCell b.coin (b.flashLight p) t) (b.focus.Γ (p.f.obj t)) :=
  (aiso (F := strip (b.flashLight p) t) (G := b.focus.gauge.atEye (p.f.obj t))
    ((S).studio.lampTrace (O).L c b.coin p t)).post b.coin.H0

lemma tagged (i t) (u : ((S).studio.film p).live i t) :
    Tagged (C := (O).C.ac) ((O).gen.obj i)
      (paidCell b.coin (b.flashLight p) t) (stampCash b.ready.tails (b.reelFrame p) i t u)
      (b.focus.Γ (p.f.obj t)) (b.ready.snap i (p.f.obj t) u) := by
  refine ⟨b.capture p t,?_⟩
  change b.coin.H0.map _ ≫ₐ (b.coin.H0.map _ ≫ₐ _) = _
  erw [← Mor.seq_assoc, ← b.coin.H0.map_seq]
  rfl

end StarFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
