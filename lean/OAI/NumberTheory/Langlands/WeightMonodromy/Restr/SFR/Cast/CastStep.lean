module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Mortar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ChipRules
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Shape
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.BandGrid

/-!
Horizontal rule after pasting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {V A G : Type}
variable (P : PlaceDiagram C (Option A) G) (W : World V (Option A) G) (v : V)
variable [Fintype A] [Measured C]
namespace Cast

variable {P W v} {s : Site A G} {x : Option A → ℝ}
  {w : ℝ} {J K : Band G}
  (R : Cast P W v s)
include R

private theorem change_hub (x y) : s.here (x-y) = W.hub v x - W.hub v y := by
  rw [R.hub, R.hub]
  simp only [Site.here]
  cases s.addr
  · simp
  · rfl

variable {y : Option A → ℝ} (le : y ≤ x) (hy : 0 ≤ width y)
include le hy

private theorem shift (hw : 0 ≤ w) (hJ : Thin J) (a b) :
    ((P.shrink x y).seg a b).push (spot P W v x w J a b) =
      ((P.emit (W.hub v x) w J y).seg a b).range := by
  rw [spot, ← Mor.range_seq, ← Mor.seg_seq, R.basic.emit_shrink le hy le_rfl hw (R.short hJ)]

private theorem push (hw : 0 ≤ w) (J : Band G) (a b) :
    ((P.shrink x y).seg a b).push (mortar P W v x w J a b) ≤ mortar P W v y w J a b := by
  rw [mortar, mortar, push_finset]
  refine Finset.sup_mono_fun fun i _ => ?_
  have h : W.hub v y ≤ W.hub v x := by
    unfold World.hub; cases W.addr v; exact le_rfl; exact le _
  rw [R.shift le hy hw (Chips.thin J i),
    ← R.basic.send_emit hy h le_rfl hw le_rfl le_rfl (R.short (Chips.thin J i)), Mor.seg_seq]
  exact Mor.range_seq_le ..

theorem step [Finite G] {Q : PhaseData G} (hv : Q.Valid) (he : Q.e = 1) (hL : Q.L = s.L)
    (wild : P.Wild W v Q s.n) :
    (mortar P W v x).Step (mortar P W v y) s (x-y) (P.shrink x y) := by
  refine ⟨fun hw _ => R.push le hy hw _, ?_, ?_⟩
  · intro hz w J hw _ a b
    rw [mortar, mortar, push_finset]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [R.change_hub, sub_eq_zero] at hz
    rw [R.shift le hy hw (Chips.thin J i), hz]
    rfl
  · intro p hp hx w hw c a b ab
    have addr : W.addr v = some (some p) := by rw [R.addr, hp]; rfl
    obtain ⟨apart, fill⟩ := Chips.period_folds hv he hL c hw
    have h := wild.reset addr le (fun i hi => sub_eq_zero.mp (hx i hi)) hy rfl
      (fun _ => w) (Chips.part (s.period c)) (fun _ => hw)
      (fun _ => R.short (Chips.thin ..)) apart hw fill (c := c)
      (fun i => Band.le_left (Chips.ne _ i) (Chips.le _ i)) ab
    rw [he, Nat.cast_one, div_one, hL] at h
    exact h

end Cast
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
