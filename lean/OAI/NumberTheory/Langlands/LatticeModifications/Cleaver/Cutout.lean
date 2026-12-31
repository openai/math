module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Ink
public import OAI.NumberTheory.Langlands.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Biscuit

/-! # The cutout glance equation -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Cache Rees _root_.CategoryTheory DG Probe

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
variable {K ι σ : Type} [Fintype σ] {T : Test ι} {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable {X Y : DGCat.{0}}


-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

variable [RoofLaw]

abbrev lineAisle (d₀ : S → Line ℚ d → Prop) : Aisle S where
  X := Line ℚ d
  K := shape ℚ d
  curtain := (spec ℚ d).curtain
  d := d₀

open Functor

variable (P : T.Pencil d s)

private theorem cut_eq :
    (P.arm.pre X).enh.h ⋙ (spec ℚ d).curtain.view X =
      T.observe X ⋙ (whiskeringLeft ..).obj P.f := by
  have a : ((spec ℚ d).curtain.view T.T).obj P.arm = P.f ⋙ T.gen :=
    P.lines_arm
  rw [Strict.enh_h, Curtain.view_pre, a]
  rfl

abbrev cutout (g : Enh X Y) (n : Nick K (cpx S) (T.Rep X)) :=
  (g.post _).comp ((P.arm.pre X).enh.comp n.tgt)
theorem cutout_glance (g : Enh X Y) (n : Nick K (cpx S) (T.Rep X))
    (d₀ : S → Line ℚ d → Prop) :
    ((lineAisle d₀).glance Y).obj (cutout P g n) =
      (soak g (ink d₀ P n)).tgt := by
  unfold cutout
  rw [Aisle.glance_post, Aisle.glance_obj, atGens_post]
  change Pad.asPad d₀ ((P.arm.pre X).enh.h ⋙ (spec ℚ d).curtain.view X)
    ((atGens _).obj n.tgt) ⋙ g.h = _
  rw [cut_eq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
