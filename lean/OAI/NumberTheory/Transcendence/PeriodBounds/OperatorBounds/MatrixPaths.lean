module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries

/-!
# AdmissibleGate paths

Adapts Schanuel.Presentation.Action, Schanuel.Presentation.Coherence.
Parallel compatibility here for arbitrary twists.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice Circuit OAI.Analysis

variable {ι : Type} [ClosureTheory] {C : PriceSystem ι} {X Y Z V : Safe C.mood}

section
variable (g : Twist X Y) (k : Twist Z V) (h : g.Active C) (j : k.Active C)
  (x : Hall C X) (z : Hall C Z)

private lemma par_valid_le (hx : x.val.Good) (hz : z.val.Good) :
    (g.par k).move C (bond x z).val ≤ (bond (g.act C h x) (k.act C j z)).val := by
  obtain ⟨p,hp,ex⟩ := hx
  obtain ⟨q,hq,ez⟩ := hz
  let p' := p.rescale (Pace.fits_of_eq g.bulk_eq)
  let q' := q.rescale (Pace.fits_of_eq k.bulk_eq)
  have hp' : p'.Good := hp.rescale _
  have hq' : q'.Good := hq.rescale _
  rw [val_bond hp hq ex ez,
    val_bond (hp'.push _ _ g.surj g.field) (hq'.push _ _ k.surj k.field)]

  · rw [Twist.move, AmbientLattice.push_le, ← Scroll.lat_rescale]
    let e := Pace.fits_of_eq (P := C.toPace) (Y.toReg.bulk_prod V).symm
    change AmbientLattice.Arrow (((p'.prod q').rescale e).lat C) ((Scroll.rescale _ e).lat C) _
    rw [Scroll.lat_rescale, Scroll.lat_rescale]
    apply AmbientLattice.Arrow.rescale
    refine (hp'.accurate C hq').arrow (M := g.mat) (N := k.mat) ?_ ?_
    · rw [Scroll.lat_push]
      exact AmbientLattice.arrow_push ..
    · rw [Scroll.lat_push]
      exact AmbientLattice.arrow_push ..
  · rw [Scroll.lat_push, Scroll.lat_rescale, ex]; rfl
  · rw [Scroll.lat_push, Scroll.lat_rescale, ez]; rfl

private lemma par_valid (hx : x.val.Good) (hz : z.val.Good) :
    (g.par k).move C (bond x z).val = (bond (g.act C h x) (k.act C j z)).val := by
  refine (par_valid_le g k h j x z hx hz).antisymm ?_
  rw [← (g.par k).inv.move_le_move, Twist.move_inv_move]
  apply (par_valid_le _ _ h.inv j.inv (g.act C h x) (k.act C j z)
    (AmbientLattice.Valid.move (σ := .good) hx g) (AmbientLattice.Valid.move (σ := .good) hz k)).trans
  have eg : g.inv.act C h.inv (g.act C h x) = x := Zone.ext (Twist.move_inv_move ..)
  have ek : k.inv.act C j.inv (k.act C j z) = z := Zone.ext (Twist.move_inv_move ..)
  rw [eg, ek]

lemma par_active (h : g.Active C) (j : k.Active C) : (g.par k).Active C := by
  change Same _ ((g.par k).move C (hallO C (X ◇ Z)).val)
  rw [← bond_hallO, par_valid g k h j _ _ (good_zeroPt ..) (good_zeroPt ..)]
  exact Zone.same _

@[local fun_prop] private lemma continuous_put (s : Twist X Y) (p : s.Active C) :
    Continuous (s.act (σ := .good) C p) :=
  Zone.isometry_point.isEmbedding.isInducing.continuous_iff.mpr
    ((s.continuous_enter C p).comp Zone.continuous_point)

lemma par_bond :
    (g.par k).act C (par_active g k h j) (bond x z) = bond (g.act C h x) (k.act C j z) := by
  induction x,z using Zone.induction₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | valid x z hx hz => exact Zone.ext (par_valid g k h j x z hx hz)

end

variable (x : Hall C X) (y : Hall C Y) (z : Hall C Z)

attribute [local fun_prop] continuous_put

lemma swap_bond (h) :
    (swapG : X ◇ Y ⇝ _).twist.act C h (bond x y) = bond y x := by
  induction x,y using Zone.induction₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y hx hy =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨q,hq,ey⟩ := hy
    apply Zone.ext
    rw [Twist.val_act, val_bond hp hq ex ey, val_bond hq hp ey ex]
    exact Twist.move_perm_track C (.of_forall fun _ => PP.track_swap ..)

lemma assoc_bond (h) :
    (assocG : (X ◇ Y) ◇ Z ⇝ _).twist.act C h (bond (bond x y) z) = bond x (bond y z) := by
  induction x,y,z using Zone.induction₃ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y z hx hy hz =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨q,hq,ey⟩ := hy
    obtain ⟨r,hr,ez⟩ := hz
    apply Zone.ext
    rw [Twist.val_act, val_bond (hp.pack hq) hr (val_bond hp hq ex ey).symm ez,
      val_bond hp (hq.pack hr) ex (val_bond hq hr ey ez).symm]
    exact Twist.move_perm_track C (.of_forall fun _ => PP.track_assoc ..)

lemma left_bond (h) :
    (leftG : _ ⇝ X).twist.act C h (bond (hallO C unitR) x) = x := by
  induction x using Zone.induction with
  | closed => exact isClosed_eq (by fun_prop) continuous_id'
  | _ x hx =>
    obtain ⟨p,hp,ex⟩ := hx
    apply Zone.ext
    rw [Twist.val_act, val_bond (Scroll.good_origin ..) hp rfl ex, ← ex]
    exact Twist.move_perm_track C (.of_forall fun _ => PP.track_unit_left ..)

lemma right_bond (h) :
    (rightG : _ ⇝ X).twist.act C h (bond x (hallO C unitR)) = x := by
  induction x using Zone.induction with
  | closed => exact isClosed_eq (by fun_prop) continuous_id'
  | _ x hx =>
    obtain ⟨p,hp,ex⟩ := hx
    apply Zone.ext
    rw [Twist.val_act, val_bond hp (Scroll.good_origin ..) ex rfl, ← ex]
    exact Twist.move_perm_track C (.of_forall fun _ => PP.track_unit_right ..)

end OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds
