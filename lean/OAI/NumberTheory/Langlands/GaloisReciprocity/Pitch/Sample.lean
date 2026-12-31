module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Bisect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Sampling Stage price via masked sections
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

namespace Geo
variable {g : Geo} (h : g.F.SlotLaw) {X Y : Shape g.K} {A B : Alphabet}
include h

theorem crop_base (y : g.F.board.Flag A) (m : Y.Starts X) (D : g.S.Flag B) :
    (g.F.crop m).flag ((g.stage y X).base D) = (g.stage y Y).base D := by
  change (g.F.crop m).flag ((g.F.slot X).adjoin ((g.F.reduce X).flag y) D) = _
  rw [Beam.flag_adjoin, ← Beam.flag_comp, h.crop_reduce]
  rfl

theorem crop_draw (m : Y.Starts X) (D : g.Addr → g.S.Flag B) :
    (g.F.crop m).flag ((g.scene X).draw D) = (g.scene Y).draw D :=
  Scene.Local.draw (g.local_crop h m) (g.scene_sound h X) (g.scene_sound h Y) D

theorem cost_partition {ι : Type} [Fintype ι] {U : ι → Shape g.K} (p : X.Partition U)
    (y : g.F.board.Flag A) (D : g.S.Flag B) (F : g.Addr → g.S.Flag (A.prod B)) :
    (g.stage y X).cost D F = ∑ i, X.weights U i * (g.stage y (U i)).cost D F := by
  unfold Stage.cost
  rw [(h.split p).pair_eq ((g.stage y X).base D), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := crop_draw h (p.mask i).starts F
  change -(_ * (((g.F.crop (p.mask i).starts).flag ((g.stage y X).base D))).pair
    ((g.F.crop (p.mask i).starts).flag ((g.scene X).draw F))) = _
  rw [crop_base h, e, ← mul_neg]

end Geo

open Bisect

theorem Probe.bisects {g : Geo} {A} (t : Probe g A) (h : g.F.SlotLaw) (y : g.F.board.Flag A) :
    Bisects (t.slot y .low) := by
  intro b
  have w (i) : (box g.K .low b).weights (fun i => box g.K .low (sub b i)) i = 1/2 := by
    rw [Shape.weights, box_low_mass, box_low_mass, div_eq_iff b.mass_pos.ne']
    simp [Box.mass, sub, len_half]
    ring
  have e := Geo.cost_partition h (partition _ .low b) y t.D t.F
  rw [Fintype.sum_bool,w,w] at e
  unfold slot Geo.box
  linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
