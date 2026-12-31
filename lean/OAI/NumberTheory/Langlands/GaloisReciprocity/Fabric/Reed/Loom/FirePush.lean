module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Comb
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Port-compatibility of activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Arith Bundle Panel

theorem flash_comb (x : L.Cut X i) (t : ℝ) :
    L.mirror X.side ((L.flash x).ge t) = (L.facet X.side x).comb.gt (-t) :=
  L.mirror_flash x t

theorem flash_mono : Monotone (fun x : L.Cut X i => L.flash x) := by
  intro x y h t
  rw [← L.mirror_le X.side, flash_comb, flash_comb]
  have g := comb_mono ((L.facet_le X.side).mpr h)
  exact Score.le_iff_gt.mp g _

theorem fire_mono : Monotone (fun x : L.Cut X i => L.fire x) :=
  fun _ _ h => Score.scale_mono (L.flash_mono h) _

theorem flash_left (j : Alphabet) (x : L.Cut X i) :
    L.flash ((L.base.slot X).push (.left i j) x) =
      (field c b).run (.left i j) (L.flash x) := by
  apply Score2.ext
  funext t
  rw [Rack.ge_run]
  apply L.mirror_inj X.side
  rw [flash_comb, facet_left, mirror, raw_push, b.coach_left,
    (L.r _).M.cut_map,(L.r _).M.cut_cyl]
  have g := L.flash_comb x t
  unfold mirror at g
  rw [g,lhs,WireSys.ArithModel.panIso,comb_gt_move,
    WireSys.ArithModel.tenPan,comb_gt_move,
    comb_gt_cyl _ ((L.r _).e.neutral_bundle _)]
  rfl

theorem flash_gate (g : i.Gate j) (x : L.Cut X i) :
    L.flash ((L.base.slot X).push g.port x) = (field c b).run g.port (L.flash x) := by
  apply Score2.ext
  funext t
  rw [Rack.ge_run]
  apply L.mirror_inj X.side
  rw [flash_comb,facet_gate,mirror,raw_push,b.coach_gate,(L.r _).M.cut_map]
  have k := L.flash_comb x t
  unfold mirror at k
  rw [k,WireSys.ArithModel.panIso,comb_gt_move]
  rfl

theorem flash_push (p : Port i j) (x : L.Cut X i) :
    L.flash ((L.base.slot X).push p x) = (field c b).run p (L.flash x) := by
  obtain ⟨_,g,rfl⟩ := p.exists_gate
  rw [Rack.push_trans,Rack.run_trans,flash_gate,flash_left]

theorem fire_push (p : Port i j) (x : L.Cut X i) (h : 0 < X.mass) :
    L.fire ((L.base.slot X).push p x) = (field c b).run p (L.fire x) := by
  apply Score2.ext
  funext t
  rw [Rack.ge_run,L.fire_ge _ h,L.fire_ge _ h,flash_push,Rack.ge_run]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
