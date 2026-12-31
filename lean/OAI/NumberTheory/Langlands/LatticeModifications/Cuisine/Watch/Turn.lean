module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Turning

The tape seen through a watch acts functorially at lit packets.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} {b c d : Batch M.N}

namespace Watch

noncomputable def mx (a : Watch M) (f : MX M b c) : MX M (a.box b) (a.box c) :=
  match a with
  | .full => f
  | .pair true _ q => f.wr q
  | .pair false _ q => f.wl q

section
variable (a : Watch M) (f g : MX M b c)

lemma mx_tape (j) : (a.mx f).tape j = a.tape (f.tape j) := by
  cases a with
  | full => rfl
  | pair r => cases r <;> rfl

lemma mx_add : a.mx (f+g) = a.mx f + a.mx g := by
  cases a with
  | full => rfl
  | pair r => cases r; exact MX.wl_add ..; exact MX.wr_add ..

lemma mx_id : a.mx (MX.id M b) = MX.id _ _ := by
  cases a with
  | full => rfl
  | pair r => cases r; exact MX.wl_id ..; exact MX.wr_id ..

lemma mx_seq (h : MX M c d) :
    a.mx (f.seq h) = (a.mx f).seq (a.mx h) := by
  cases a with
  | full => rfl
  | pair r => cases r; exact MX.wl_seq ..; exact MX.wr_seq ..

end

variable [Serre.Available.{0}]
variable (U : UFrame I) (v : Viewer M)


private lemma money_add (f g : MX M b c) :
    mealMap U v.lamp ((f+g).tape v.mask) =
      mealMap U v.lamp (f.tape v.mask) + mealMap U v.lamp (g.tape v.mask) := by
  have e : ((f+g).tape v.mask).map v.lamp =
      fun i => (f.tape v.mask).map v.lamp i + (g.tape v.mask).map v.lamp i := by
    funext i
    change (v.lamp i).eye.map ((f+g).fire i (v.mask i)) = _
    rw [MX.fire_add, Bench.Eye.map_add]
    rfl
  unfold mealMap
  rw [e]
  unfold ULPlan.totalMap
  split
  · rw [ULPlan.map_add,Mor.add_seq,Mor.seq_add]
  · rw [add_zero]

variable (a : Watch M)

lemma turn_add (f g : MX M b c) :
    a.turn U v (f+g) = a.turn U v f + a.turn U v g := by
  simp only [turn, ← mx_tape]
  rw [mx_add, money_add U v]

lemma turn_id :
    a.turn U v (MX.id M b) = aid _ := by
  rw [turn, ← mx_tape, mx_id]
  exact mealMap_id U v.lamp _

lemma turn_seq (f : MX M b c) (g : MX M c d)
    (h : (plank U v.lamp).ok (glow v.lamp (a.box c))) :
    a.turn U v (f.seq g) = a.turn U v f ≫ₐ a.turn U v g := by
  simp only [turn, ← mx_tape]
  rw [mx_seq, ← mealMap_seq _ _ h]
  rfl

lemma turn_zero : a.turn U v (0 : MX M b c) = 0 := by
  have h := turn_add U v a (0 : MX M b c) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma turn_same {f g : MX M b c} (h : f.Same U g) :
    a.turn U v f = a.turn U v g := by
  have k : (a.mx f).Same U (a.mx g) := by
    cases a with
    | full => exact h
    | pair r => cases r; exact h.wl _; exact h.wr _
  simp only [turn, ← mx_tape]
  exact mealMap_congr _ (k.mono fun _ i => i _)

end Watch
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
